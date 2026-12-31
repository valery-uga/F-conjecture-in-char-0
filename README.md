# The F-conjecture is false

This repository contains the Lean 4 verifications for Valery Alexeev’s *The F-conjecture is false* and the full proofs for the explicit counterexample in [Appendix D](Appendix-D/).

[**An explicit marked rational curve outside the F-cone** (PDF)](Appendix-D/solution.pdf) · [**Supporting notes** (PDF)](Appendix-D/notes.pdf) · [**Appendix D in Lean**](Appendix-D/F-concrete-lean/src/Result.lean)

## What is verified

**Theorem 1.1.** Let $p>2^{816}$ be prime and put $k=\mathbb{Q}(\zeta_{3p})$. Enumerate $k(t)$ without repetitions, starting with $0,1,t$. For all sufficiently large $m$, the rational curve $c_m$ obtained from the first $m$ entries and the mark at infinity has numerical class outside the F-cone of $\overline{M}_{0,m+1}$. The threshold may depend on the enumeration, and this proof gives no numerical value for it. [Appendix D](#appendix-d) specifies a finite family directly for one prime.

The proof takes the standard geometric facts about $\overline{M}_{0,n}$ from Section 3 as explicit hypotheses. These include the behavior of F-curves under forgetful maps and the degree of the cotangent class at infinity on F-curves. Lean derives the height formula for the family. The construction of the moduli space and its intersection theory from first principles is outside the scope of the formalization.

- [Main theorem](lean-main/MainTheorem.lean#L93) and [version with a prescribed primitive root](lean-main/PrescribedRoot.lean#L39)
- [Geometric hypotheses](lean-main/README.md#exactly-what-is-assumed) and [statements printed by Lean](lean-main/statements.txt)
- [Full guide to the main proof](lean-main/README.md)

**Theorem 3.13.** For the same field, no $\sigma$-finite measure on the space of colorings satisfies (F1) and (F2). This is the formulation in Remark 3.14. The Lean proof of this assertion is independent of the geometric hypotheses above.

- [Definitions of the coloring space and the two conditions](lean-comparison/ZeroPaper.lean#L12)
- [Proof of the measure obstruction](lean-comparison/ZeroPaper.lean#L178) and [second proof using the estimates at all places](lean-comparison/PaperConclusion.lean#L11)

Remark 3.15 explains where the formal argument differs from the paper. In particular, it derives the recurrence result from the density Hales–Jewett theorem. The filename `f-conjecture-zero.tex` in the source and verification records refers to an earlier draft. The [statement of Theorem 1.1](lean-main/theorem-source.txt) is unchanged.

### Appendix D

**Theorem D.1.** For $p=2^{1279}-1$, mark the projective line at infinity and at all the polynomials in the explicit coefficient box $L_B$. The resulting curve lies outside the F-cone. Section 1 of the [companion paper](Appendix-D/solution.pdf) defines $B$. The number of marks is

$$
n_0=1+(2B+1)^{2(p-1)(B+1)}.
$$

**Proposition D.6.** The integral divisor $D_B$ constructed in Section 11 of the companion paper is F-nef and has strictly negative degree on this curve.

The [supporting notes](Appendix-D/notes.pdf) give the detailed proofs. The [Appendix D guide](Appendix-D/README.md) matches the results to the companion paper and the Lean declarations. In [Result.lean](Appendix-D/F-concrete-lean/src/Result.lean), `ConcreteF.fixed_not_decomposed` proves the numerical obstruction without hypotheses. With the standard geometric inputs of Section 3 of the original paper, `ConcreteF.counterexample` proves the closed immersion, exclusion from the F-cone and the divisor intersection statements.

## Running the checks

Install [Elan](https://github.com/leanprover/elan) and Git. Both Lean projects pin Lean 4.33.1 and the same [Mathlib revision](lean-main/lakefile.toml).

### Appendix D checks

Run the following from the repository root with Python 3.9 or later. The first command checks the small examples. The remaining commands build the Lean modules, run the Lean examples and replay the proofs. This check is independent of the build in `lean-main`.

```sh
python3 Appendix-D/check_examples.py
(
  cd Appendix-D/F-concrete-lean &&
  lake exe cache get &&
  lake env python3 verify.py --work .check --all --examples --replay
)
```

See the [build instructions](Appendix-D/F-concrete-lean/README.md#reproduce-the-checks) for offline and incremental checks.

### Theorems 1.1 and 3.13

From the repository root, run

```sh
cd lean-main
lake exe cache get
lake env sh verify.sh
```

The script prints `Build and logs in ...`, compiles the main proof, checks its dependencies and assumptions, and replays the proof terms. Keep the build directory for the next step.

To check the proofs of Theorem 3.13, stay in `lean-main` and replace `/path/to/build` with the directory printed above.

```sh
lake env sh ../lean-comparison/check.sh /path/to/build
```

This command reuses the compiled `FullProof.olean`, compiles the six comparison modules in a separate temporary directory, and checks the dependencies of both proofs.

### Replaying the comparison proofs

To replay all 18 comparison results, stay in `lean-main`. Replace the two paths below with the directories that `verify.sh` prints after `Build and logs in` and `check.sh` prints after `Comparison build in`. Run the setup and one of the two replay commands in the same shell.

```sh
build='/path/printed/after/Build and logs in'
comparison='/path/printed/after/Comparison build in'
replay=$(mktemp)
cat > "$replay" <<'SH'
#!/bin/sh
# Run from lean-main using "lake env sh" with the build paths from the README.
# $1 = main build, $2 = comparison build, $3 = optional Lean4Lean executable.
set -eu
build=${1:?Supply the directory printed by verify.sh}
comparison=${2:?Supply the directory printed by check.sh}
test -s "$build/FullProof.olean"
test -s "$comparison/PaperConclusion.olean"
export LEAN_PATH="$comparison:$build:${LEAN_PATH:?Run under lake env}"
export LEAN_NUM_THREADS=1
modules=ZeroPaper,PaperDensity,PaperUpper,PaperDirections,PaperLocalisation,PaperConclusion

# Read only theorem names from the archived logs. Each checker computes and
# replays their full set of dependencies from the newly compiled modules.
second=${3:-}
set -- $(awk '$1 == "Endpoint" {print $2}' \
  ../lean-comparison/fresh.log ../lean-comparison/*.fresh.log)
[ "$#" -eq 18 ] || { echo "Expected 18 theorems" >&2; exit 1; }
if [ -n "$second" ]; then
  "$second" "$modules" "$@"
fi
lean -j1 -M 9000 --run FromScratch.lean "$modules" "$@"
SH
```

To replay the proofs with **Lean alone**, run

```sh
lake env sh "$replay" "$build" "$comparison"
```

To use **both Lean4Lean and Lean**, follow the [optional second checker instructions](lean-main/README.md#optional-second-checker) through `lake build second`. If you already built the checker, reuse the value of `d` from that step. Then run

```sh
lake env sh "$replay" "$build" "$comparison" "$d/lean4lean/.lake/build/bin/second"
```

The script reads only the theorem names from the archived logs. Each checker replays the proofs from the newly compiled modules. The archived logs report results by module. This combined run counts shared dependencies once and checks 77,316 declarations across the 18 results.

## Verification records

The [Lean replay](lean-main/fresh.log) and the [Lean4Lean replay](lean-main/second.log) cover 90,088 declarations for the eight main results. The only axioms reported are `propext`, `Classical.choice`, and `Quot.sound`. See the [instructions for the optional second checker](lean-main/README.md#optional-second-checker). The comparison directory contains separate replay logs for the [first proof](lean-comparison/fresh.log) and the [second proof](lean-comparison/PaperConclusion.fresh.log).

The [Appendix D kernel replay](Appendix-D/F-concrete-lean/audit/replay.log) checked 21,418 theorem endpoints and 123,789 declarations. The [theorem signatures](Appendix-D/F-concrete-lean/audit/result.log) show the hypotheses of each main result. The [proof map](Appendix-D/F-concrete-lean/PROOF-MAP.md) traces the argument through the modules.

To check the recorded file digests without running Lean, start at the repository root and run

```sh
(cd lean-main && shasum -a 256 -c SHA256SUMS.txt)
(cd lean-comparison && shasum -a 256 -c SHA256SUMS.txt)
(cd Appendix-D && shasum -a 256 -c SHA256SUMS)
(cd Appendix-D/F-concrete-lean && shasum -a 256 -c SHA256SUMS)
```

## Attribution

The density Hales–Jewett sections of [FullProof.lean](lean-main/FullProof.lean) adapt Jan Hubička’s Lean formalization. See the [source, credits, and changes](lean-main/DHJ.md) and the [Apache 2.0 license](lean-main/DHJ-LICENSE) for those sections.

The [Appendix D attribution](Appendix-D/F-concrete-lean/DHJ.md) describes how the quantitative proof uses this material.
