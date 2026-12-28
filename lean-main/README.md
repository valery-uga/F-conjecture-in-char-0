# Theorem 1.1 in Lean

[Manuscript statement](theorem-source.txt) · [Main theorem](MainTheorem.lean#L93) · [Version with a specified primitive root](PrescribedRoot.lean#L39) · [Statements printed by Lean](statements.txt) · [Geometric assumptions](ModuliFacts.lean#L22) · [Checks](#verification)

**Result.** Lean proves Theorem 1.1 of *f-conjecture-zero.tex* under the standard geometric inputs described below. For every prime \(p>2^{816}\) and every enumeration of \(\mathbf Q(\zeta_{3p})(t)\) beginning with \(0,1,t\), there is an \(N\ge3\) such that every \(m\ge N\) gives a closed immersion \(c_m\) whose numerical class lies outside the F-cone. The threshold may depend on the enumeration. It works for all embeddings into algebraically closed fields of characteristic zero.

The target in Lean is a proper scheme equipped with the geometry of §3. The theorem quantifies over every such choice of data. Instantiating these data with the moduli functor of stable pointed curves and constructing its numerical intersection theory from first principles are outside this conditional proof.

## Reading the statement

* [ZeroMain.theorem_1_1](MainTheorem.lean#L93) uses Mathlib's cyclotomic field of order \(3p\). Lean counts from zero. The \(m\) finite marks are indexed by \(\mathrm{Fin}\ m\), and the additional mark at infinity is the distinguished element of \(\mathrm{Option}\ (\mathrm{Fin}\ m)\). [The positions equivalence](MainTheorem.lean#L23) identifies the **given ordered prefix** with the finite set used by the numerical proof.
* [ZeroMain.c_spec](MainTheorem.lean#L52) characterizes the chosen extension uniquely by its configuration at all but finitely many parameters. The coefficients are mapped through the field embedding while \(t\) stays fixed. [ZeroMain.theorem_1_1_at_root](PrescribedRoot.lean#L39) gives the conclusion for **every** morphism realizing that configuration and constructs the embedding taking the source primitive root to the prescribed one.
* [ZeroMain.uniform_separation](MainTheorem.lean#L73) gives more information than cone exclusion. The same integers \(a_T\) work over all embeddings. For \(D=\sum_{|T|\ge3}a_T\pi_T^*\psi_\infty\), Lean proves \(D\cdot F>0\) for every F-curve and \(D\cdot[c_m]<0\). Here \(\pi_T\) retains the finite marks in \(T\) and infinity.

## Exactly what is assumed

The assumptions are ordinary arguments of the theorem. This makes it possible to inspect the entire interface independently of the long numerical proof. The two relevant files are [CurveClasses.lean](CurveClasses.lean) and [ModuliFacts.lean](ModuliFacts.lean).

| Geometric input | Lean declaration | Meaning on the moduli space |
|---|---|---|
| Proper space and numerical classes | [Space](ModuliFacts.lean#L25), [CurveClasses](CurveClasses.lean#L24) | Interpret \(X\) as \(\overline M_{0,A\sqcup\{\infty\}}\), its smooth configuration points in the affine coordinate with root at infinity, \(N_1\) over the reals, and the pushforward \(f_*[\mathbf P^1]\). The F-curve generators are indexed by rooted four-partitions. |
| Extension of a list | [ExtendsLists](ModuliFacts.lean#L65) | The smooth family from any distinct list of rational sections extends to a morphism, as in §3.2. This consequence of properness is supplied explicitly. Lean proves uniqueness. |
| Four-point normalization | [FourPoint](ModuliFacts.lean#L69) | Forgetting to \(\infty,i,j,k\) is a morphism to the projective line. In coordinates \(x_i=0,x_j=1\) its value is \(x_k\). |
| Forgetful morphisms | [Retain](ModuliFacts.lean#L99), [Forget](CurveClasses.lean#L57) | On smooth points the map drops the other labels. Numerical pushforward is linear and functorial. A partition with all four parts surviving maps to the restricted F-class, and a lost part gives zero (Lemma 3.1). |
| Cotangent intersections | [psi_F](CurveClasses.lean#L30) | The root cotangent class has degree one on a spine carrying the root and zero on a fixed root tail (Lemma 3.2). |
| Sections after stabilization | [Kapranov](ModuliFacts.lean#L78) | The sections have no common zero. Their smooth values are the ordered differences up to a common choice of fiber basis (Lemma 3.3). |
| Pullback to the line | [Kapranov.pullback](ModuliFacts.lean#L89) | The projection formula and the description of a generated line bundle on \(\mathbf P^1\) as \(\mathcal O(d)\). Its pulled-back sections have degree at most \(d\), with the coefficient of degree \(d\) giving the value at infinity in a fiber basis. |

Neither a height formula for a family nor a test for cone nonmembership is included in these hypotheses. The [F-cone](CurveClasses.lean#L38) is defined as the span of the F-classes over the nonnegative reals. Naming the three nonroot parts in different orders has no effect on the set of generators. [Normalization of any four-partition](RestrictedPartition.lean#L54) is checked separately.

## What Lean derives

1. [The source curve](ParameterLine.lean) is the scheme \(\operatorname{Proj} L[X_0,X_1]\). Lean constructs the [standard affine chart](CanonicalLine.lean) and [point at infinity](Infinity.lean). The chart comes from dehomogenizing fractions of degree zero. Any cofinite set of affine parameters has dense image. [Separatedness](DenseMaps.lean) then gives uniqueness and the global four-point identity. [The closed immersion proof](Families.lean#L38) uses that identity.
2. [The calculation on F-curves](CurveClasses.lean#L70) combines the two forgetful cases with the cotangent intersection for the restricted partition. The result is exactly the indicator of \(\chi(T)=\{1,2,3\}\). A label from the part of infinity in \(T\) makes this zero even when all three other colors occur.
3. [The family calculation](Families.lean#L84) first forgets the other labels. The sections on the target have no common zero, including at the actual point at infinity. [The degree proof](PullbackDegree.lean#L84) compares polynomial minors on a cofinite set, proves the coordinate ideal is the unit ideal and deduces \(\pi_T^*\psi_\infty\cdot[c_m]=\ell(T)\). It works after every field embedding.
4. [The numerical obstruction](FullProof.lean#L79327) gives failure of the finite height equations for every sufficiently long prefix. The [integral separator](FullProof.lean#L68108) produces integer coefficients for the two strict signs. [Separation.lean](Separation.lean#L70) transports the coefficients to the original numbered marks. Linearity gives nonnegativity on the entire F-cone, excluding the given class.

The proof passes from geometry to the finite height equations. The previously formalized numerical proof handles compactness, the coloring measure, recurrence and the contradiction. This avoids taking Propositions 3.4 or 3.5 as assumptions. The numerical proof uses a direct arithmetic argument and a different final count from the manuscript. It proves the main result without verifying every intermediate claim in its printed form. No effective value of \(N\) is extracted.

## Verification

The source package includes the full numerical dependency, all twelve new proof modules, the checking programs and the version pins. It requires Lean 4.33.1 and Mathlib at revision `0df444a360eaa60ab8c11dca51a86af692955474`.

| Check | Record |
|---|---|
| Compilation from source with warnings treated as errors | [Numerical proof](FullProof.log) and [new modules](compile.log) |
| Axiom audit of all 294 declarations in the twelve modules and dependency check on ten geometric inputs | [Assumption audit](assumptions.log) |
| Logical dependencies of the theorem, the numerical obstruction and the geometric deductions | [Dependency report](dependencies.log) |
| Replay of eight results and all their dependencies from empty environments | [Lean](fresh.log) and [Lean4Lean](second.log) |

The main theorem alone uses 89,068 declarations. The eight results together use 90,088 distinct declarations, including 68,575 theorems. The latter count includes the variant with a prescribed root and the check of the point at infinity. Both replays allow only `propext`, `Classical.choice` and `Quot.sound`, checked against their types in Lean's core. The geometric hypotheses remain visible in the theorem type. Both checkers use Lean's representation of expressions. Checking proof terms does not by itself validate the interpretation of the supplied geometric data.

### Run the checks

From the directory containing this file, with the pinned toolchain installed, use the following commands. The first obtains the dependencies if needed. The second builds in a fresh temporary directory, prints its path, compiles the full proof, checks the dependencies and runs the Lean replay.

```sh
lake exe cache get
lake env sh verify.sh
```

For an offline build with prebuilt packages at the pinned revisions, use `MATHLIB_PACKAGES=/absolute/path/to/.lake/packages sh verify.sh`. The recorded build used such a local cache. The [object digests](objects.sha256) refer to that build and may depend on the platform. The package contains no compiled objects. The [source and record digests](SHA256SUMS.txt) can be checked with `shasum -a 256 -c SHA256SUMS.txt` without running a proof checker.

### Optional second checker

The supplied [adapter](Second.lean) uses Lean4Lean's replay routine. To include the second replay, build it in a separate checkout using the same Lean version. The two replays then run concurrently.

```sh
d=$(mktemp -d)
git clone https://github.com/digama0/lean4lean.git "$d/lean4lean"
git -C "$d/lean4lean" checkout --detach 8a3735aa0b6674445a04ec48a75fdbdd3343020a
cp Second.lean "$d/lean4lean/"
printf '\n[[lean_exe]]\nname = "second"\nroot = "Second"\n' >> "$d/lean4lean/lakefile.toml"
(cd "$d/lean4lean" && ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1 lake build second)
SECOND="$d/lean4lean/.lake/build/bin/second" lake env sh verify.sh
```

### Provenance

[FullProof.lean](FullProof.lean) is the unchanged numerical and projective development from the project's `F-large-n/proof/audit/lean/tools` directory. Its fourteen density Hales–Jewett sections are adapted from [Jan Hubička's Lean development](https://github.com/janhubicka/lean-density-hales-jewett/tree/c7fc08a7863f5dabe43d0f9f46a7eb10d428e6ba). Attribution and changes are recorded in that source and the [license](DHJ-LICENSE) is included. The [Lean replay](FromScratch.lean) and Lean4Lean adapter come from the same audit directory. The [statement excerpt](theorem-source.txt) is the text of `thm:main` in `f-conjecture-zero.tex`.
