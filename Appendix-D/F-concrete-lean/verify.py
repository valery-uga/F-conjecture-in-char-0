#!/usr/bin/env python3
"""Recompile the verified statements from sources, optionally replay their kernels.

Only the pinned Lean toolchain and Mathlib and its dependencies are needed.
No .olean file for the F-conjecture project is distributed here.
"""
import argparse
import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parent
SOURCES = (ROOT / "prior", ROOT / "src")
PIN = (ROOT / "lean-toolchain").read_text().strip()


def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def files():
    d = {}
    for directory in SOURCES:
        for name in sorted(directory.glob("*.lean")):
            if name.stem in d:
                raise ValueError("duplicate Lean module " + name.stem)
            d[name.stem] = name
    return d


def imports(path):
    return re.findall(r"^import\s+([\w.]+)\s*$", path.read_text(), re.M)


def graph(d):
    result = {}
    for name, path in d.items():
        result[name] = set()
        for imp in imports(path):
            if imp in d:
                result[name].add(imp)
            elif imp.split(".")[0] not in {"Init", "Lean", "Mathlib", "Std", "Batteries", "Qq", "Aesop"}:
                raise RuntimeError("Unknown dependency " + imp + " in " + name)
    return result


def closure(deps, initial):
    result = set(initial)
    todo = list(initial)
    while todo:
        name = todo.pop()
        for dep in deps[name]:
            if dep not in result:
                result.add(dep)
                todo.append(dep)
    return result


def library_path():
    """Collect Mathlib roots without importing prebuilt project modules."""
    if os.environ.get("MATHLIB_PACKAGES"):
        parent = Path(os.environ["MATHLIB_PACKAGES"]).resolve()
        paths = sorted(parent.glob("*/.lake/build/lib/lean"))
    elif os.environ.get("MATHLIB_CACHE_TREE"):
        parent = Path(os.environ["MATHLIB_CACHE_TREE"]).resolve()
        paths = [parent / ".lake/build/lib/lean"]
        paths += sorted(parent.glob(".lake/packages/*/.lake/build/lib/lean"))
    else:
        paths = [Path(x).resolve() for x in os.environ.get("LEAN_PATH", "").split(os.pathsep) if x]
        paths = [p for p in paths if not any((p / (name + ".olean")).exists()
            for name in ("MainTheorem", "FullProof", "ExactTestsRun", "WindowsProof", "Result"))]
    if not any((p / "Mathlib").is_dir() for p in paths):
        raise RuntimeError("Mathlib objects unavailable. Use lake env python3 verify.py, or see README.md.")
    return os.pathsep.join(str(p) for p in paths)


def build(args, work):
    d = files()
    deps = graph(d)
    targets = list(args.modules or ["Result"])
    if args.examples:
        for example in sorted((ROOT / "examples").glob("*.lean")):
            targets.extend(imp for imp in imports(example) if imp in d)
    if args.replay and "Result" not in targets:
        targets.append("Result")
    required = set(d) if args.all else closure(deps, targets)
    objects, logs = work / "build", work / "log"
    for directory in (work, logs, objects):
        directory.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, ELAN_TOOLCHAIN=PIN, LEAN_NUM_THREADS="1")
    env["LEAN_PATH"] = str(objects) + os.pathsep + library_path()
    env.pop("LEAN_AUDIT_INVENTORY", None)
    env.pop("LEAN_AUDIT_ALL", None)
    binary = shutil.which("lean")
    if binary is None:
        raise RuntimeError("Lean not found")
    version = subprocess.check_output([binary, "--version"], env=env, cwd=ROOT, text=True).strip()
    print(version, flush=True)
    if "version 4.33.1," not in version:
        raise RuntimeError("This development requires Lean 4.33.1")
    pending = set(required)
    completed = {}
    active = {}
    start = time.monotonic()
    state_path = work / "built.json"
    stored = json.loads(state_path.read_text()) if state_path.is_file() and args.resume else {}
    count = 0

    def compile_one(n):
        p = d[n]
        log = logs / (n + ".log")
        out = objects / (n + ".olean")
        threads, mb = ("2", "11500") if n == "FullProof" else ("1", "7500")
        cmd = [binary, "-j" + threads, "-M", mb, "-DwarningAsError=true",
               "-R", p.parent.name, "-o", str(out), str(p.relative_to(ROOT))]
        if args.gate:
            cmd = [sys.executable, str(args.gate)] + cmd
        with log.open("w") as stream:
            test = subprocess.run(cmd, cwd=ROOT, env=env, stdout=stream, stderr=subprocess.STDOUT)
        body = log.read_text()
        if test.returncode or not out.is_file() or re.search(r"\bsorryAx\b|\bwarning:|\berror:", body):
            print(body[-2400:], flush=True)
            raise RuntimeError("Compilation or verification failed at " + n)
        return digest(out)

    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        while pending or active:
            choices = [m for m in sorted(pending) if deps[m].issubset(completed)]
            for n in choices:
                if len(active) == args.jobs:
                    break
                if "FullProof" in active or (n == "FullProof" and active):
                    continue
                f = digest(d[n])
                key = hashlib.sha256(json.dumps([version, f,
                    sorted((m, completed[m]["key"]) for m in deps[n])]).encode()).hexdigest()
                out = objects / (n + ".olean")
                pending.remove(n)
                if (stored.get(n,{}).get("key") == key and out.is_file() and
                        digest(out) == stored[n].get("object")):
                    completed[n] = stored[n]
                    continue
                print(f"{len(completed)+1:3}/{len(required):3}  {n}", flush=True)
                active[n] = (key, pool.submit(compile_one, n))
            if not active:
                if pending and not choices:
                    raise RuntimeError("Dependency cycle at " + str(sorted(pending)[:5]))
                continue
            done, _ = concurrent.futures.wait([a[1] for a in active.values()],
                return_when=concurrent.futures.FIRST_COMPLETED)
            for n, (key, future) in list(active.items()):
                if future in done:
                    completed[n] = dict(key=key, object=future.result())
                    count += 1
                    active.pop(n)
            state_path.write_text(json.dumps({**stored, **completed}, sort_keys=True))
    state_path.write_text(json.dumps({**stored, **completed}, sort_keys=True))
    print(f"Checked {len(completed)} modules. Compiled {count} in {time.monotonic()-start:.1f} s.",flush=True)
    if args.examples:
        for example in sorted((ROOT / "examples").glob("*.lean")):
            print("Example", example.stem, flush=True)
            cmd = [binary, "-j1", "-M", "7500", "-DwarningAsError=true", str(example.relative_to(ROOT))]
            if args.gate:
                cmd = [sys.executable, str(args.gate)] + cmd
            subprocess.run(cmd, cwd=ROOT, env=env, check=True)
    if args.replay:
        roots = [s for s in (ROOT / "endpoints.txt").read_text().splitlines() if s and s[0] != "#"]
        modules = "Result"
        if args.all:
            modules = ",".join(sorted(required))
            env["LEAN_AUDIT_ALL"] = "1"
        cmd = [binary, "-j1", "-M", "11500", "--run", "Replay.lean", modules, *roots]
        if args.gate:
            cmd = [sys.executable, str(args.gate)] + cmd
        subprocess.run(cmd, env=env, cwd=ROOT, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("-j", "--jobs", type=int, default=1, help="maximal simultaneous compilations")
    parser.add_argument("--all", action="store_true", help="also build the additional lemmas and comparisons")
    parser.add_argument("--examples", action="store_true", help="also run the small example files")
    parser.add_argument("--replay", action="store_true", help="replay the main dependencies in an empty kernel")
    parser.add_argument("--work", type=Path, help="keep build products and logs here")
    parser.add_argument("--resume", action="store_true", help="reuse unchanged objects from a previous local run")
    parser.add_argument("--gate", type=Path, help=argparse.SUPPRESS)
    parser.add_argument("modules", nargs="*", help="entry modules, default Result")
    args = parser.parse_args()
    if args.gate:
        args.gate = args.gate.resolve()
    if args.work:
        build(args, args.work.resolve())
    else:
        with tempfile.TemporaryDirectory(prefix="concrete-check-") as tmp:
            build(args, Path(tmp))


if __name__ == "__main__":
    main()
