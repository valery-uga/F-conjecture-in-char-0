# An explicit marked rational curve outside the F-cone

This package contains the Lean proof of the new argument for the fixed example in Theorem 1.1 of *An explicit marked rational curve outside the F-cone*. The geometric conclusion takes the standard moduli-space facts as parameters. The numerical obstruction has **no hypotheses**.

## Start with the result

Open [Result.lean](src/Result.lean) for the statements or [the printed signatures](audit/result.log) for the types Lean checked. The namespace is `ConcreteF`.

| Theorem | Conclusion |
|---|---|
| `checkProposed_true` | The Boolean for the exact prime and radius equals `true`. The proof is deductive, so it needs no enumeration of the box. |
| `fixed_not_decomposed` | No finite nonnegative real combination of rooted partition columns gives the prescribed height vector. |
| `fixed_minor_positive` | The integer sum of squared cofactor weights is strictly positive. |
| `counterexample` | The marks are distinct. The unique realized curve has a left inverse, is a closed immersion, and its class lies outside the F-cone. Both divisors are F-nef. The first degree is strictly negative and the normalized degree is exactly −1. |
| `complex_counterexample` | The geometric conclusion `Verified` for the particular complex root in equation (1.1). Its only inputs are the moduli-space model and its standard facts. |

The earlier implications beginning with `verification_from_` are intermediate reductions. In particular [ArchFinish.lean](src/ArchFinish.lean) proves the complex-place estimate used in the last of these reductions.

## The exact input

The parameters are

    p = 2^1279 − 1,    d = 2(p−1),    B = H_{1000000}[id](2^(2^4096)).

The recursion and its specialization are in [Growth.lean](src/Growth.lean), [Radius.lean](src/Radius.lean), and [ExactTestsProposed.lean](src/ExactTestsProposed.lean). The complex root is exp(2πi/(3p)). Over an algebraically closed field of characteristic zero, any primitive (3p)-th root ξ works.

The distinguished mark is ∞. Each integral d-by-(B+1) matrix with entries in [−B,B] gives the mark

    z_A(t) = ∑_{j=0}^B (∑_{i=0}^{d−1} a_{ij} ξ^i) t^j.

There are 1 + (2B+1)^(d(B+1)) marks. See [Marks.lean](src/Marks.lean) and [Family.lean](src/Family.lean). The linear functionals [D and D₁](src/Fixed.lean) use the integral cofactor coefficients of §11 and their rational normalization on the same space. [CofactorOrder.lean](src/CofactorOrder.lean) checks independence of display order.

## Mathematical scope

The model `M : ZeroMain.Space L Labels` contains the proper scheme, configurations, numerical classes, F-curve classes and the cycle map. [CurveClasses.lean](prior/CurveClasses.lean) defines the ordinary real F-cone and the root cotangent degree on F-curves. [ModuliFacts.lean](prior/ModuliFacts.lean) specifies `M.StandardFacts` through extension of section lists, normalized four-point morphisms, and forgetful morphisms with numerical and Kapranov section data. Identifying these data with the usual moduli space is the accepted standard-geometric input. This project does not construct the moduli space in Mathlib.

The proof derives the sign for the specified integer without an additional analytic, counting, timing, or large-radius hypothesis. [PROOF-MAP.md](PROOF-MAP.md) traces the proof, including places where the formal argument uses different estimates from the exposition. This result concerns the stated example. It does not certify every intermediate assertion or every auxiliary variant in the manuscript.

## Reproduce the checks

Use Lean 4.33.1, Mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474`, and Python 3.9 or later. With elan and access to the pinned dependencies, run these commands in the extracted directory.

    shasum -a 256 -c SHA256SUMS
    lake exe cache get
    lake env python3 verify.py --work .check --all --examples --replay

With a local Mathlib tree containing compiled dependencies in .lake/build/lib/lean and .lake/packages, use this offline command instead of the two Lake commands.

    MATHLIB_CACHE_TREE=/path/to/mathlib python3 verify.py --work .check --all --examples --replay

Use a new work directory for a clean build. For later incremental checks, add `--resume`. The script checks the source files, their local import graph and the object hashes before reuse. The default is one job. Use `--jobs 2` when memory permits. The large prior module FullProof builds alone. No project objects are required or distributed.

[verify.py](verify.py) compiles in import order with warnings treated as errors. The three small examples check executable routines on toy inputs. [Replay.lean](Replay.lean) checks the [listed endpoints](endpoints.txt) and, with `--all`, every project theorem with its transitive dependencies. It reconstructs the declarations in an empty trust-level-zero environment with the Lean kernel and compares their types, universe parameters and values. This is a second kernel pass using the same implementation. The only allowed axioms are `propext`, `Classical.choice`, and `Quot.sound`. Explicit parameters in a theorem are separate from this axiom check.

See [audit/README.md](audit/README.md) for the recorded run and [modules.tsv](modules.tsv) for the import graph. The 13 prior modules include the earlier geometric framework and FullProof, with its attribution to the density Hales–Jewett development. See [DHJ-LICENSE](DHJ-LICENSE).
