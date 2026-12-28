# Density Hales–Jewett theorem

The fourteen sections beginning with `DHJ` in [FullProof.lean](FullProof.lean) are adapted from the following work.

* Jan Hubička, Matěj Konečný and Stevo Todorčević, [*A proof of the density Hales–Jewett theorem*](https://arxiv.org/abs/2612.40705).
* Jan Hubička, [*Density Hales–Jewett: Lean formalization of a self-contained proof*, version 0.1.0](https://github.com/janhubicka/lean-density-hales-jewett/tree/c7fc08a7863f5dabe43d0f9f46a7eb10d428e6ba). Commit `c7fc08a7863f5dabe43d0f9f46a7eb10d428e6ba`. These fourteen sections are distributed under the [Apache License 2.0](DHJ-LICENSE).

## Changes to the upstream sources

The fourteen sections contain the dependencies of `DensityHalesJewett/Main.lean` and the theorem itself. They retain the upstream namespace. The local development renames the modules with the prefix `DHJ`, adjusts line breaks around attributes, and adds attribution and `#print axioms` commands. In the combined file, imports are collected at the beginning.

Three further changes adapt the proof from Lean 4.35.0-rc3 to Lean 4.33.1 and the Mathlib revision used here.

- `DHJAveraging` imports `Mathlib.Data.Real.Basic`.
- `DHJConstruction` uses `if_neg` for a conditional.
- `DHJCompletion` compares two finite enumerations explicitly using `density_fintype_irrel` and equality of their cardinalities by `Subsingleton.elim`.

The application to recurrence appears in the sections on words in [FullProof.lean](FullProof.lean).
