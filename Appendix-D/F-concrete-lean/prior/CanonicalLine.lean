import ParameterLine
import Mathlib.Algebra.Polynomial.Homogenize

/-!
# The standard affine chart of the projective line

Dehomogenizing a fraction of degree zero identifies the coordinate ring of
D₊(X₁) with L[t]. Homogenization proves both injectivity and surjectivity.
The chart is dense because the homogeneous zero ideal belongs to it.
-/

open CategoryTheory AlgebraicGeometry
open scoped Polynomial
noncomputable section

namespace ZeroMain

universe u
attribute [local instance] MvPolynomial.gradedAlgebra
namespace Canonical
variable (L : Type u) [Field L]

abbrev grading := MvPolynomial.homogeneousSubmodule (Fin 2) L
abbrev denom := (MvPolynomial.X 1 : MvPolynomial (Fin 2) L)
abbrev chartRing := HomogeneousLocalization.Away (grading L) (denom L)

open HomogeneousLocalization

theorem denom_degree : denom L ∈ grading L 1 :=
  (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X L 1)

/-- Dehomogenize a binary form by setting the second coordinate to 1. -/
def dehom : MvPolynomial (Fin 2) L →+* L[X] :=
  (MvPolynomial.aeval ![Polynomial.X, 1]).toRingHom

theorem dehom_denom : dehom L (denom L) = 1 := by
  simp [dehom, denom]

theorem dehom_powers (v : Submonoid.powers (denom L)) :
    dehom L v.val = 1 := by
  obtain ⟨x, n, rfl⟩ := v
  simp [dehom_denom]

/-- The induced regular function on the affine chart. -/
def restrict : chartRing L →+* L[X] :=
  (IsLocalization.lift (S := Localization.Away (denom L)) (g := dehom L)
    (M := Submonoid.powers (denom L)) (fun v => (dehom_powers L v).symm ▸ isUnit_one)).comp
      (algebraMap (chartRing L) (Localization.Away (denom L)))

theorem restrict_mk (n : ℕ) (x : MvPolynomial (Fin 2) L) (hx : x ∈ grading L (n • 1)) :
    restrict L (Away.mk (grading L) (denom_degree L) n x hx) = dehom L x := by
  rw [restrict, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply,
    Away.val_mk, Localization.mk_eq_mk', IsLocalization.lift_mk'_spec, dehom_powers, one_mul]

theorem restrict_bijective : Function.Bijective (restrict L) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro y
    obtain ⟨n, x, hx, rfl⟩ := Away.mk_surjective (grading L) (denom_degree L) y
    rw [restrict_mk]
    intro h
    have hh := Polynomial.homogenize_eq_of_isHomogeneous
      ((MvPolynomial.mem_homogeneousSubmodule _ _).mp hx) h
    rw [Polynomial.homogenize_zero] at hh
    apply HomogeneousLocalization.val_injective
    rw [Away.val_mk, ← hh, Localization.mk_zero, val_zero]
  · intro p
    let n := p.natDegree
    have hn : p.homogenize n ∈ grading L (n • 1) := by
      rw [smul_eq_mul, mul_one]
      exact (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
        (Polynomial.isHomogeneous_homogenize _)
    refine ⟨Away.mk (grading L) (denom_degree L) n _ hn, ?_⟩
    rw [restrict_mk]
    exact Polynomial.aeval_homogenize_X_one p le_rfl

/-- The standard chart is affine one-space with coordinate X₀/X₁. -/
def chartEquiv : chartRing L ≃+* L[X] :=
  RingEquiv.ofBijective (restrict L) (restrict_bijective L)

/-- The homogeneous zero ideal is generic on the projective line. -/
def genericPoint : ProjectiveSpectrum (grading L) :=
  ⟨⊥, Ideal.isPrime_bot, fun h => MvPolynomial.X_ne_zero (R := L) (1 : Fin 2)
    (Ideal.mem_bot.mp (h (HomogeneousIdeal.mem_irrelevant_of_mem (grading L)
      Nat.zero_lt_one (denom_degree L))))⟩

theorem dense_away : DenseRange (Proj.awayι (grading L) (denom L)
    (denom_degree L) Nat.zero_lt_one) := by
  rw [DenseRange, ← Scheme.Hom.coe_opensRange, Proj.opensRange_awayι]
  have hg : genericPoint L ∈ Proj.basicOpen (grading L) (denom L) :=
    fun h => MvPolynomial.X_ne_zero _ (Ideal.mem_bot.mp h)
  refine Dense.mono (Set.singleton_subset_iff.mpr hg) ?_
  intro y
  exact (ProjectiveSpectrum.le_iff_mem_closure (grading L) (genericPoint L) y).mp
    (show (⊥ : HomogeneousIdeal (grading L)) ≤ y.asHomogeneousIdeal from bot_le)

/-- The structure map on Proj given by the constant homogeneous polynomials. -/
def structureMap : P1 L ⟶ base L :=
  Proj.toSpecZero (grading L) ≫ Spec.map (CommRingCat.ofHom (algebraMap L (grading L 0)))

/-- Coordinate chart [t : 1] on the projective line. -/
def affineChart : Spec (CommRingCat.of L[X]) ⟶ P1 L :=
  Spec.map (chartEquiv L).toCommRingCatIso.hom ≫
    Proj.awayι (grading L) (denom L) (denom_degree L) Nat.zero_lt_one

instance : IsOpenImmersion (affineChart L) := by
  unfold affineChart P1
  infer_instance

theorem dense_chart : DenseRange (affineChart L) := by
  let f := Spec.map (chartEquiv L).toCommRingCatIso.hom
  exact (dense_away L).comp (Scheme.Hom.surjective f).denseRange
    (Scheme.Hom.continuous _)

theorem restrict_constant (c : L) :
    restrict L (fromZeroRingHom (grading L) (Submonoid.powers (denom L))
      (algebraMap L (grading L 0) c)) = Polynomial.C c := by
  have he : (fromZeroRingHom (grading L) (Submonoid.powers (denom L))
      (algebraMap L (grading L 0) c)).val =
      algebraMap (MvPolynomial (Fin 2) L) (Localization.Away (denom L)) (MvPolynomial.C c) := by
    change Localization.mk (MvPolynomial.C c) (1 : Submonoid.powers (denom L)) = _
    exact Localization.mk_one_eq_algebraMap _
  rw [restrict, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply, he,
    IsLocalization.lift_eq]
  change MvPolynomial.aeval ![Polynomial.X, 1] (MvPolynomial.C c) = _
  exact MvPolynomial.aeval_C _ _

theorem chart_over : affineChart L ≫ structureMap L =
    Spec.map (CommRingCat.ofHom (Polynomial.C : L →+* L[X])) := by
  unfold affineChart structureMap P1 base
  rw [Category.assoc, ← Category.assoc (Proj.awayι ..), Proj.awayι_toSpecZero,
    ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext c : 2
  exact restrict_constant L c

end Canonical

/-- The projective line over L with the usual affine coordinate. -/
def canonicalLine (L : Type u) [Field L] : LineData L where
  toBase := Canonical.structureMap L
  chart := Canonical.affineChart L
  chart_open := inferInstance
  chart_dense := Canonical.dense_chart L
  chart_over := Canonical.chart_over L

end ZeroMain
