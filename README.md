# The F-conjecture is false

Lean 4 verifications for Valery Alexeev’s *The F-conjecture is false*.

## What is verified

**Theorem 1.1.** Let $p>2^{816}$ be prime and put $k=\mathbb{Q}(\zeta_{3p})$. Enumerate $k(t)$ without repetitions, starting with $0,1,t$. For all sufficiently large $m$, the rational curve $c_m$ obtained from the first $m$ entries and the mark at infinity has numerical class outside the F-cone of $\overline{M}_{0,m+1}$. The threshold may depend on the enumeration. The proof gives no numerical value for it.

The proof takes the standard geometric facts about $\overline{M}_{0,n}$ from Section 3 as explicit hypotheses. These include the behavior of F-curves under forgetful maps and the degree of the cotangent class at infinity on F-curves. Lean derives the height formula for the family. The construction of the moduli space and its intersection theory from first principles is outside the scope of the formalization.

- [Main theorem](lean-main/MainTheorem.lean#L93) and [version with a prescribed primitive root](lean-main/PrescribedRoot.lean#L39)
- [Geometric hypotheses](lean-main/README.md#exactly-what-is-assumed) and [statements printed by Lean](lean-main/statements.txt)
- [Full guide to the main proof](lean-main/README.md)

**Theorem 3.13.** For the same field, no $\sigma$-finite measure on the space of colorings satisfies (F1) and (F2). This is the formulation in Remark 3.14. The Lean proof of this assertion is independent of the geometric hypotheses above.

- [Definitions of the coloring space and the two conditions](lean-comparison/ZeroPaper.lean#L12)
- [Proof of the measure obstruction](lean-comparison/ZeroPaper.lean#L178) and [second proof using the estimates at all places](lean-comparison/PaperConclusion.lean#L11)

Remark 3.15 explains where the formal argument differs from the paper. In particular, it derives the recurrence result from the density Hales–Jewett theorem. The filename `f-conjecture-zero.tex` in the source and verification records refers to an earlier draft. The [statement of Theorem 1.1](lean-main/theorem-source.txt) is unchanged.

## Running the checks

Install [Elan](https://github.com/leanprover/elan) and Git. The project pins Lean 4.33.1 and the [Mathlib revision](lean-main/lakefile.toml). From a clone of this repository, run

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

## Verification records

The [Lean replay](lean-main/fresh.log) and the [Lean4Lean replay](lean-main/second.log) cover 90,088 declarations for the eight main results. The only axioms reported are `propext`, `Classical.choice`, and `Quot.sound`. See the [instructions for the optional second checker](lean-main/README.md#optional-second-checker). The comparison directory contains separate replay logs for the [first proof](lean-comparison/fresh.log) and the [second proof](lean-comparison/PaperConclusion.fresh.log).

To check the recorded source and log digests without running Lean, start at the repository root and run

```sh
(cd lean-main && shasum -a 256 -c SHA256SUMS.txt)
(cd lean-comparison && shasum -a 256 -c SHA256SUMS.txt)
```

## Attribution

The density Hales–Jewett sections of [FullProof.lean](lean-main/FullProof.lean) adapt Jan Hubička’s Lean formalization. See the [source, credits, and changes](lean-main/DHJ.md) and the [Apache 2.0 license](lean-main/DHJ-LICENSE) for those sections.
