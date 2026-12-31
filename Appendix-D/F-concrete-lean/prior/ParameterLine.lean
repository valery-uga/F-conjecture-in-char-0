import DenseMaps
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.Polynomial.Roots

/-!
# The parameter line and its evaluation maps

Use the scheme Proj of the polynomial ring in two variables. A coordinate
on its dense affine chart sends an element of the ground field to a
scheme-valued point by evaluation of polynomials.
-/

open CategoryTheory AlgebraicGeometry Filter
open scoped Polynomial
noncomputable section

namespace ZeroMain

universe u
attribute [local instance] MvPolynomial.gradedAlgebra

variable (L : Type u) [Field L]

/-- Spectrum of the ground field. -/
def base : Scheme.{u} := Spec (CommRingCat.of L)

/-- The parameter scheme with homogeneous coordinates indexed by 0 and 1. -/
def P1 : Scheme.{u} := Proj (MvPolynomial.homogeneousSubmodule (Fin 2) L)

instance : Scheme.IsSeparated (P1 L) := by unfold P1; infer_instance

instance : IsReduced (P1 L) := by
  unfold P1
  apply +allowSynthFailures isReduced_of_isReduced_stalk
  intro x
  let A := MvPolynomial.homogeneousSubmodule (Fin 2) L
  let I := x.asHomogeneousIdeal.toIdeal
  have : I.IsPrime := x.isPrime
  have : _root_.IsReduced (HomogeneousLocalization.AtPrime A I) :=
    isReduced_of_injective (algebraMap (HomogeneousLocalization.AtPrime A I)
      (Localization.AtPrime I)) (HomogeneousLocalization.val_injective _)
  exact isReduced_of_injective (Proj.stalkIso A x).hom.hom
    (Proj.stalkIso A x).commRingCatIsoToRingEquiv.injective

/-- A choice of affine coordinate over the base on the parameter scheme. -/
structure LineData where
  toBase : P1 L ⟶ base L
  chart : Spec (CommRingCat.of L[X]) ⟶ P1 L
  chart_open : IsOpenImmersion chart
  chart_dense : DenseRange chart
  chart_over : chart ≫ toBase = Spec.map (CommRingCat.ofHom (Polynomial.C : L →+* L[X]))

variable {L}

/-- Evaluation at an affine parameter, as a morphism from the ground field. -/
def evalPoint (r : L) : base L ⟶ Spec (CommRingCat.of L[X]) :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom r))

/-- Any cofinite set of rational parameters is dense on the affine line. -/
theorem evalPoint_dense [Infinite L] (s : Set L) (hs : s ∈ cofinite) :
    Dense (⋃ i ∈ s, Set.range (evalPoint i)) := by
  let U : Set (PrimeSpectrum L[X]) := ⋃ i ∈ s, Set.range (evalPoint i)
  have hv : PrimeSpectrum.vanishingIdeal U = ⊥ := by
    refine bot_unique fun p hp => Ideal.mem_bot.mpr ?_
    apply p.eq_zero_of_infinite_isRoot
    refine frequently_cofinite_iff_infinite.mp (Eventually.frequently ?_)
    filter_upwards [hs] with i hi
    let z : PrimeSpectrum L := ⟨⊥, Ideal.isPrime_bot⟩
    have hz := (PrimeSpectrum.mem_vanishingIdeal U p).mp hp (evalPoint i z)
      (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi, Set.mem_range_self z⟩⟩)
    exact Ideal.mem_bot.mp (show p.eval i ∈ (⊥ : Ideal L) from hz)
  change Dense U
  rw [dense_iff_closure_eq, ← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure,
    hv, PrimeSpectrum.zeroLocus_bot]

namespace LineData
variable (B : LineData L)

theorem reduced (_B : LineData L) : IsReduced (P1 L) := inferInstance

theorem sep : IsSeparated B.toBase := inferInstance

/-- The point with affine coordinate r on the parameter scheme. -/
def atPoint (r : L) : base L ⟶ P1 L := evalPoint r ≫ B.chart

theorem over (r : L) : B.atPoint r ≫ B.toBase = 𝟙 (base L) := by
  have h : (Polynomial.evalRingHom r).comp Polynomial.C = RingHom.id L := by
    ext c
    exact Polynomial.eval_C
  rw [atPoint, Category.assoc, B.chart_over, evalPoint]
  unfold base
  rw [← Spec.map_comp,
    ← CommRingCat.ofHom_comp, h]
  exact Spec.map_id _

theorem dense [Infinite L] (s : Set L) (hs : s ∈ cofinite) :
    Dense (⋃ i ∈ s, Set.range (B.atPoint i)) := by
  refine B.chart_dense.dense_of_mapsTo B.chart.continuous (evalPoint_dense s hs) ?_
  intro x hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  obtain ⟨e, y, rfl⟩ := Set.mem_iUnion.mp hi
  exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨e, y, rfl⟩⟩

end LineData
end ZeroMain
