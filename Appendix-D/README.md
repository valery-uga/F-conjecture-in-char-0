# Appendix D · An explicit curve outside the F-cone

[**Main paper (PDF)**](solution.pdf) · [**Supporting notes (PDF)**](notes.pdf) · [**Lean statements**](F-concrete-lean/src/Result.lean) · [**Proof map**](F-concrete-lean/PROOF-MAP.md) · [**Build instructions**](F-concrete-lean/README.md)

This directory accompanies Appendix D of *The F-conjecture is false*. The full proofs appear in two documents.

- [*An explicit marked rational curve outside the F-cone*](solution.pdf) (47 pages) presents the explicit family and the separating divisor. The guide at the end of Section 11 points to the detailed proofs. Section 12 explains the scope of the Lean verification.
- [*Supporting notes*](notes.pdf) (302 pages) gives the detailed constructions and estimates in A–X. In particular, A explains how the finite tests fit together, and V proves the bound on the coefficients of the labels.

Numbered references such as Section 6 point to the main paper. Lettered references such as A.5 point to the supporting notes. Keep both PDFs in the same folder with their original filenames to follow links between them in a compatible PDF reader.

| Result in Appendix D | Location in the main paper | Main Lean declarations in `ConcreteF` |
| --- | --- | --- |
| Theorem D.1, the explicit curve outside the F-cone | Theorem 1.1 (1)–(3) and Theorem 1.2 | `fixed_not_decomposed`, `counterexample` |
| Proposition D.6, the integral F-nef divisor of negative degree | Theorem 1.1 (4) and Proposition 11.1 | `fixed_minor_positive`, `fixed_degree`, `counterexample` |

The numerical obstruction is unconditional. The geometric statements use the standard assumptions on the moduli space specified in [ModuliFacts.lean](F-concrete-lean/prior/ModuliFacts.lean) and [CurveClasses.lean](F-concrete-lean/prior/CurveClasses.lean). The [theorem signatures](F-concrete-lean/audit/result.log) and [kernel replay report](F-concrete-lean/audit/replay.log) record the verified results.

## Reproducing the checks

Run `python3 check_examples.py` from this directory for the small exact calculations in Section 12. The [script](check_examples.py) uses only the Python standard library.

For the Lean verification, start in [F-concrete-lean](F-concrete-lean/) and follow its [reproduction instructions](F-concrete-lean/README.md#reproduce-the-checks). The project pins Lean 4.33.1 and the Mathlib revision. It includes the prior modules, [density Hales–Jewett attribution](F-concrete-lean/DHJ.md), verification scripts, and recorded checks.

To check the distributed files, run both commands from this directory.

```sh
shasum -a 256 -c SHA256SUMS
(cd F-concrete-lean && shasum -a 256 -c SHA256SUMS)
```
