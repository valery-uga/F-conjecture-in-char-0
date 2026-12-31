# Density Hales–Jewett sources

The fourteen sections in [FullProof.lean](prior/FullProof.lean#L68460) with source notices for `DensityHalesJewett` are adapted from the following work.

* Jan Hubička, Matěj Konečný and Stevo Todorčević, [*A proof of the density Hales–Jewett theorem*](https://arxiv.org/abs/2612.40705).
* Jan Hubička, [*Density Hales–Jewett: Lean formalization of a self-contained proof*, version 0.1.0](https://github.com/janhubicka/lean-density-hales-jewett/tree/c7fc08a7863f5dabe43d0f9f46a7eb10d428e6ba), commit `c7fc08a7863f5dabe43d0f9f46a7eb10d428e6ba`. The included material is distributed under the [Apache License 2.0](DHJ-LICENSE).

The prior development combined the dependencies of `DensityHalesJewett/Main.lean` into one file, retaining the namespace and source notices. The adaptations for Lean 4.33.1 include the real-number import for [Averaging](prior/FullProof.lean#L68679), the conditional in [Construction](prior/FullProof.lean#L70027), and the comparison of finite enumerations in [Completion](prior/FullProof.lean#L70966).

The quantitative argument uses this material in [WordPartition.lean](src/WordPartition.lean), [WordSpace.lean](src/WordSpace.lean), [WordInduction.lean](src/WordInduction.lean), and [WordLine.lean](src/WordLine.lean). See the [proof map](PROOF-MAP.md) for the resulting bound.
