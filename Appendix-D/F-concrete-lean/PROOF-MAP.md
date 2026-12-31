# Which statements have been proved?

The main namespace is `ConcreteF`. The entry point is [Result](src/Result.lean).
The proof script imports every dependency of these declarations. The
[replay log](audit/replay.log) covers the supplementary results as well.

## The exact family and its sign

| Statement | Verified content |
| --- | --- |
| [primeP_prime](src/Prime.lean), [radius_exact](src/Radius.lean) | The prime and exact recursive integer in the paper, with no search over radii |
| [fixed_family](src/Family.lean) | Distinct sections, unique extension, a left inverse to the map, and the closed immersion |
| [fixed_degree](src/Fixed.lean) | The degree of the proposed integral cofactor divisor is the negative of the sum of squared weights |
| [checkProposed_iff](src/ExactTestsRun.lean) | A finite Boolean is true exactly when the fixed height vector has no nonnegative decomposition |
| [exact_geometry and verification_iff](src/Result.lean) | The proposed geometric conclusion for these divisors is equivalent to that Boolean being true |

[ArchFinish](src/ArchFinish.lean) proves the sign by finite estimates on the
specified input. [Result](src/Result.lean) gives the unqualified arithmetic
statements `checkProposed_true`, `fixed_not_decomposed` and
`fixed_minor_positive`. The corresponding geometric statements are
`verified`, `counterexample` and `complex_counterexample`.

The Boolean includes the exact heights and an integer search for a
separating vector. The proof uses its equivalence to nondecomposability.
[Comparison](src/Comparison.lean) is a separate comparison with an older
eventual obstruction. The proof for the chosen radius does not require
searching for a larger one.

## What happens if the candidate decomposes?

1. [MarksBudgetFixed](src/MarksBudgetFixed.lean) clears denominators
   for the complete finite list obtained by the four field operations.
   The earlier integer recursion pays for it inside the prescribed box.
2. [Scales](src/Scales.lean) constructs a finite table satisfying
   `Core`. The table has the local height identities, quantitative
   boundary control, and a bound on its enlarged support. In particular
   no infinite invariant law is being assumed here.
3. [WindowsProof](src/WindowsProof.lean) proves why the two nested
   choices of stages suffice. [Observation](src/Observation.lean) and
   [CommonDraw](src/CommonDraw.lean) supply the upper estimate for the
   same distribution as the lower estimate after the two nets.
   Those conclusions use the observations and other explicit inputs in
   their statements.
4. [SupportedOnly](src/SupportedOnly.lean) gives a sufficient condition
   for the contradiction. [GeometryComplete](src/GeometryComplete.lean)
   proves both geometric branches under Core and explicit timing
   bounds. The analytic inputs here are supplied by the two final
   constructions below, one for color movement and one for the complex places.

## Two-ray calculation

[WordLine](src/WordLine.lean) proves the density Hales–Jewett bound
using only finite inequalities. For an alphabet with at most x letters
and density at least 1/x, with x at least 100, the required length
is at most H₁ applied to the identity at x. The new finite proof adapts and uses the
DensityHalesJewett lemmas included in FullProof. The license and
upstream attribution are included.

[RayMatrix](src/RayMatrix.lean) extracts a small family of pairs from
one ray. [WordRays](src/WordRays.lean) chooses a single word length
before seeing this family. [RayPattern](src/RayPattern.lean) applies
the eight-mark exclusion to the resulting affine configurations.
[RaySequence](src/RaySequence.lean) builds the multiplicative laws,
and [RayChosen](src/RayChosen.lean) selects a common averaging stage.
The transfer and incidence counts meet in [RayCountCombined](src/RayCountCombined.lean).
[RayCanonical](src/RayCanonical.lean) proves the inequality in the
normalized coordinates.

[MoveVertexSecond](src/MoveVertexSecond.lean) and
[DoubleCover](src/DoubleCover.lean) explain its relevance to the
second occurrence of each color. To obtain a third point off a line,
[ThirdGeometry](src/ThirdGeometry.lean) selects two transverse spokes
from each center. [LoneDilate](src/LoneDilate.lean) constructs two
almost invariant functions and [TwoCenter](src/TwoCenter.lean) bounds
their common large values using the row exclusion.
[RayComplete](src/RayComplete.lean) combines these estimates into
the full nine-representative certificate.

## The regular second plane

[JointCombine](src/JointCombine.lean) gains a translation estimate from
the two dilation estimates, inside the specified windows. Three
nonconcurrent sides give two independent shifts in
[PencilTriple](src/PencilTriple.lean). [PencilCommon](src/PencilCommon.lean)
accounts for the choices needed on one window. [PencilAll](src/PencilAll.lean)
covers all certificates in the bounded list.

[RegularBound](src/RegularBound.lean) proves an explicit level bound
for the first local witnesses. This statement still allows both finite
and infinite places. [InvariantScale](src/InvariantScale.lean) uses
contraction of the translation direction to exclude an invariant
dilation on the regular event.

For any ordered triple with three distinct slopes, the fourth point
has the same color as the chosen first vertex. The ordered condition
records that equality. [ChildBase](src/ChildBase.lean) supplies an
invariant base witness if both endpoint colors are absent off the
horizontal side. [ChildOff](src/ChildOff.lean) applies the dilation
exclusion to this case. [ChildSideApplied](src/ChildSideApplied.lean)
gets a horizontal repeat of the fourth point, which lies off both
remaining sides. [ChildPlane](src/ChildPlane.lean) combines the two
estimates. The resulting regular second-plane bound is unconditional
given Core and the stated numerical ranges.

## First tags and the confined case

[RegularOrder](src/RegularOrder.lean) keeps the pointwise threshold
independent of later movement accuracy. [InitialOffer](src/InitialOffer.lean)
constructs both families for every outer interval. [InitialTags](src/InitialTags.lean)
selects one finite place on each eligible safe row and proves the
boundary error estimate. The loss from complex places is bounded in [ArchFinish](src/ArchFinish.lean).
[FourShared](src/FourShared.lean) supplies the finite-place color estimates.

[SupportSeed](src/SupportSeed.lean) pays for two occurrences of each
color in the confined case. [LocalizationProblem](src/LocalizationProblem.lean)
records an intermediate sufficient set of estimates on these rows.
[ConfineWindow](src/ConfineWindow.lean) combines the four choices
of two endpoints, one from each of two colors. [ConfineFamily](src/ConfineFamily.lean)
and [ConfineCollect](src/ConfineCollect.lean) then allow the supporting
points to depend on the row. [SupportNames](src/SupportNames.lean)
handles color choices. [SupportPrice](src/SupportPrice.lean) proves
that these constructions fit on the retained draw and gives a single
function for translations and dilations along the supporting line.

[JointShifts](src/JointShifts.lean) combines two commuting shifts.
[TransverseCost](src/TransverseCost.lean) uses the exclusion of
off-line occurrences of an endpoint color. [SupportWindow](src/SupportWindow.lean)
gives the resulting 8β estimate, and separately reduces the
confined case to a 2^−43 bound on the rows above the line threshold.
The two types of failure are bounded separately below.

## Multiple pole tests

[PoleFlat](src/PoleFlat.lean) chooses a common level using the drop
in the minimum pair mass. [PoleAverage](src/PoleAverage.lean)
estimates two overlapping lists of N tests. Their squared difference
has integral at most 4ρ + 2/N, since only the diagonal terms of the
two self-products can exceed the common upper bound. [PoleLoss](src/PoleLoss.lean)
converts this into an exceptional mass estimate averaged over the
translations. [PoleMany](src/PoleMany.lean) uses ρ = β³/128, with
Nρ ≥ 2, to bound the loss by β.

[PoleDensity](src/PoleDensity.lean) derives the change in mass from
the norm of a shifted function. [PoleTransport](src/PoleTransport.lean)
applies the preceding finite estimate to the square of this function
on table positions. [PoleAffine](src/PoleAffine.lean) and
[PolePairs](src/PolePairs.lean) give the substitutions for two
distinct poles. [PoleReturn](src/PoleReturn.lean) moves a lone pole
and proves the weighted many-poles lemma. [PoleWitness](src/PoleWitness.lean)
applies [ChildBaseAffine](src/ChildBaseAffine.lean) to achieve the
required drift and bounds the loss on active rows by 1/u for u ≥ 2048.


## The confined child

[PolePartner](src/PolePartner.lean) uses oddness to find the two
differently colored points on a ray. [PoleCoordinates](src/PoleCoordinates.lean)
locates them in the child chart. [PoleStep](src/PoleStep.lean)
and [PoleColors](src/PoleColors.lean) use two constant cross ratios
to compare points of the ray via a shared partner at a different pole.

[PolePath](src/PolePath.lean) chooses one intermediate amplitude
outside a finite set of size at most 8N(N+1). It works simultaneously
for all step counts 1 through N on each of the two paths.
[PoleMarch](src/PoleMarch.lean) propagates equality along every step
after one translated pole passes the test. [PoleRayExclusion](src/PoleRayExclusion.lean)
bounds the total loss on these paths by 2/u.

[PoleChild](src/PoleChild.lean) translates failure in the child
into the absence conditions needed for this estimate. [PoleNamed](src/PoleNamed.lean)
connects the estimates for each choice of representatives and ray.
[PoleFit](src/PoleFit.lean) and [PolePrice](src/PolePrice.lean) check
the arithmetic and all union bounds. The resulting theorem
[Second.confined_child](src/PoleSupport.lean) has error 2^−44 for
the correct fourth color. The reduction in [WrongColor](src/WrongColor.lean)
retains only the incorrect color as a geometric error. It also requires
the separate first-place and second-stage analytic estimates.

## The quadratic side in the wrong-color case

[FixedPencil](src/FixedPencil.lean) shows how four tricolored triangles
force the prescribed line or a nonconcurrent triple of lines.
[FixedAll](src/FixedAll.lean) supplies a common window for all such
choices. [FixedBase](src/FixedBase.lean) obtains a witness for base
dilations fixing the supporting line of the actual placement.

[QuadraticShift](src/QuadraticShift.lean) and
[QuadraticOff](src/QuadraticOff.lean) show that two translations in
conjugate quadratic directions sum to a linear transverse direction.
[QuadraticRatios](src/QuadraticRatios.lean) proves that the return
parameters avoid both exceptional signs. [QuadraticExclusion](src/QuadraticExclusion.lean)
estimates the mass above any given threshold for a witness with the
required translation drift. The following steps apply this estimate to the wrong-color rows.

## Reordering at an incorrect fourth color

[FlatWrong](src/FlatWrong.lean) places the original first vertex
last and the wrong endpoint first. In these coordinates 0 and 1 form
the horizontal side. [CrossedChild](src/CrossedChild.lean) and
[FlatCopies](src/FlatCopies.lean) supply an off-side marker and the
second copies. [FlatQuadratic](src/FlatQuadratic.lean) supplies a
marker for the side from 1 to X. [FlatRegularEx](src/FlatRegularEx.lean)
bounds the regular event by translating in the new chart.
[FlatLast](src/FlatLast.lean) reduces the remaining geometric estimate
to a mass of at most 6 times 2^−50 for each ordering, on the event
where the last side from 0 to X has no exit.

## The final oblique side

[ObliqueAnchor](src/ObliqueAnchor.lean) and [ObliqueStar](src/ObliqueStar.lean)
provide the five marked points for the exceptional row test.
[ObliqueOverlap](src/ObliqueOverlap.lean) and [ObliqueTest](src/ObliqueTest.lean)
obtain a single contracting scalar for the supported odd rows.
[ObliqueFreqFour](src/ObliqueFreqFour.lean) proves a frequency
estimate for two new points at the same pole, after two returns.
[ObliqueMixedBounded](src/ObliqueMixedBounded.lean) combines an
unrestricted dilation at one center with small motions at another.

[ObliqueInvariant](src/ObliqueInvariant.lean) obtains the first base
witness without a coverage loss. [ObliquePole](src/ObliquePole.lean)
uses the four endpoint marks and the two new partners to obtain a
second base witness. [ObliqueBlend](src/ObliqueBlend.lean) retains
the contracting scalar. [ObliqueRare](src/ObliqueRare.lean) and
[ObliqueIntegrate](src/ObliqueIntegrate.lean) integrate against the
affine sample, with an error independent of the number of atoms.

[ObliqueCount](src/ObliqueCount.lean) and [ObliquePrice](src/ObliquePrice.lean)
account for the two returns and the union of all choices.
[ObliqueLabels](src/ObliqueLabels.lean) proves a loss of at most
2 times 2^−50 per ordering, and supplies the required bound on the
wrong fourth color. [GeometryComplete](src/GeometryComplete.lean)
combines all four estimates and proves the bound for both branches.

## Linear translation witnesses

[LinearFull](src/LinearFull.lean) gives error at most 32/u for
failure of a child certificate in an ordered triangle. The error can
be made small enough for a prescribed finite family of triangles.
[LinearWindow](src/LinearWindow.lean) and [LinearCommon](src/LinearCommon.lean)
choose compatible windows. The constant direction and the difference
of the two endpoints span every linear direction. [LinearCombine](src/LinearCombine.lean)
combines the parent and child witnesses. [LinearBound](src/LinearBound.lean)
gives a level of 1/(jump 110 x) independent of the later drift accuracy.
The pole directions in the auxiliary horizontal tests can be rational
functions with a pole, so this theorem alone does not settle those tests.

## Reading the final proof from the conclusion

1. [Result](src/Result.lean) obtains `checkProposed_true` from
   `Windows.Arch.Assembly.proposed`. The equivalences in
   [ExactTestsRun](src/ExactTestsRun.lean) give the height obstruction
   and strict sign. [RankGeometry](src/RankGeometry.lean) and
   [Fixed](src/Fixed.lean) apply the resulting integral coefficient array
   and its rational normalization to the curve.
2. [ReturnNested](src/ReturnNested.lean) proves `nested_input`. Under a
   putative decomposition of the original box it constructs a table
   carrying the extra coordinate changes. `positive_of_nested` uses
   [WindowsProof](src/WindowsProof.lean) to derive the contradiction
   once localization is supplied.
3. [ColorReduction](src/ColorReduction.lean) proves `from_colors`.
   Its two inputs are proved in [FourShared](src/FourShared.lean) and
   [ArchFinish](src/ArchFinish.lean). This explains why the alternative
   reductions in Result can have extra parameters although the arithmetic
   conclusion has none.

## Four observations at a common place

[StarTriple](src/StarTriple.lean) assembles an ordinary and two starred
families on a horizontal triangle. [ReturnMotion](src/ReturnMotion.lean)
and [ReturnMain](src/ReturnMain.lean) recover a family on the original
plane. [ReturnConflict](src/ReturnConflict.lean) permits comparison in
a nonconstant direction. [ReturnSimultaneous](src/ReturnSimultaneous.lean)
bounds the exceptional mass for all four families by 486/u per face.
[FourPrice](src/FourPrice.lean) accounts for both plane radii and the
chosen threshold. [FourMany](src/FourMany.lean) proves a common scale
for the whole finite list, and [FourPack](src/FourPack.lean) constructs
the indexed systems.

[GroupShared](src/GroupShared.lean) compares places with previously assigned
ones. [ObserveFinish](src/ObserveFinish.lean) and [ObserveAny](src/ObserveAny.lean)
control perturbations in the different color namings. [ObserveFinal](src/ObserveFinal.lean),
[ColorMenu](src/ColorMenu.lean) and [ColorTiming](src/ColorTiming.lean)
pass to active vertices and uniform finite-place color estimates.
[FourShared](src/FourShared.lean) closes these estimates on the table
obtained from the prescribed example.

## Excluding complex places

The following files give a finite version of the argument of Note R.

* [ArchCall](src/ArchCall.lean), [ArchAlign](src/ArchAlign.lean) and
  [ArchTranslate](src/ArchTranslate.lean) place the horizontal families
  at the designated label. [ArchQuiet](src/ArchQuiet.lean) converts the
  observations into the three rational-coordinate estimates.
* [ArchScalar](src/ArchScalar.lean) uses a single reciprocal integer to
  contract the translation tests at one infinite place.
  [ArchSample](src/ArchSample.lean) uses a rectangle of rational numbers
  of the form j/N^i. [ArchCandidates](src/ArchCandidates.lean) bounds the
  list, its entries and the failure to find an inactive candidate.
* [GridClear](src/GridClear.lean) and [GridPitch](src/GridPitch.lean)
  give integer grids with a common denominator. [GridCost](src/GridCost.lean)
  checks the change of scale. The uniform discrepancy estimate in
  [GridMass](src/GridMass.lean) incurs no factor for the number of later
  requests. [GridQuartet](src/GridQuartet.lean) and
  [GridActive](src/GridActive.lean) apply it to activity in the pole planes.
* [MeshEnds](src/MeshEnds.lean) and [MeshColors](src/MeshColors.lean)
  handle the endpoints. [MeshNear](src/MeshNear.lean) gives the neighboring
  quartet. [MeshCross](src/MeshCross.lean) finds a disagreement record at
  the first change of the indicator along the mesh.
* [WalkChart](src/WalkChart.lean) uses the coordinate map that sends
  R(X) to R(X+s−c)/(X+s−c). In this frame X maps to 1 and 1 maps to
  1/(X+s−c). The certificate in [WalkWeak](src/WalkWeak.lean) and the
  two affine shifts in [WalkFamily](src/WalkFamily.lean) therefore
  give both required directions. [WalkSelect](src/WalkSelect.lean)
  keeps them at the same complex place. This is a simplification of
  the contraction step in Note R §8.
* [WalkDirected](src/WalkDirected.lean) proves directed recurrence.
  [WalkDivision](src/WalkDivision.lean) synchronizes two positive returns.
  [WalkInside](src/WalkInside.lean) checks the intermediate points.
  [WalkSegment](src/WalkSegment.lean) proves the finite line contradiction,
  and [WalkEliminate](src/WalkEliminate.lean) bounds the cost of each record.
* [ArchSchedule](src/ArchSchedule.lean) fixes the depths.
  [ArchFirst](src/ArchFirst.lean), [ArchSecond](src/ArchSecond.lean) and
  [ArchThird](src/ArchThird.lean) check the order and costs of the three
  calls. [ArchActivity](src/ArchActivity.lean) fits the returned grid
  requests inside the second depth. [ArchRecords](src/ArchRecords.lean)
  sums the per-record bounds. Finally [ArchFinish](src/ArchFinish.lean)
  excludes the complex labels and proves the sign.

## Logical scope

The moduli-space assumptions are the explicit data in
[ModuliFacts](prior/ModuliFacts.lean) and [CurveClasses](prior/CurveClasses.lean).
The height obstruction and positivity of the normalizing integer are
independent of these data. See the [checked signatures](audit/result.log),
[build instructions](README.md) and [replay log](audit/replay.log).
