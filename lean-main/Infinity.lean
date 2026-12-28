import CanonicalLine

/-!
# The parameter at infinity

The point [1 : 0] lies on the other chart. Its second coordinate vanishes,
so it is outside the affine chart used for evaluating the rational functions.
-/

open CategoryTheory AlgebraicGeometry HomogeneousLocalization
noncomputable section

namespace ZeroMain

universe u
attribute [local instance] MvPolynomial.gradedAlgebra

variable (L : Type u) [Field L]

namespace Canonical

abbrev num := (MvPolynomial.X 0 : MvPolynomial (Fin 2) L)

theorem num_degree : num L ∈ grading L 1 :=
  (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X L 0)

def evalInfinity : MvPolynomial (Fin 2) L →+* L :=
  MvPolynomial.eval ![1, 0]

theorem evalInfinity_powers (v : Submonoid.powers (num L)) :
    evalInfinity L v.val = 1 := by
  obtain ⟨x, n, rfl⟩ := v
  simp [evalInfinity, num]

def infinityHom : Away (grading L) (num L) →+* L :=
  (IsLocalization.lift (S := Localization.Away (num L)) (g := evalInfinity L)
    (M := Submonoid.powers (num L)) (fun v => (evalInfinity_powers L v).symm ▸ isUnit_one)).comp
      (algebraMap _ (Localization.Away (num L)))

theorem infinity_constant (c : L) :
    infinityHom L (fromZeroRingHom (grading L) (Submonoid.powers (num L))
      (algebraMap L (grading L 0) c)) = c := by
  have he : (fromZeroRingHom (grading L) (Submonoid.powers (num L))
      (algebraMap L (grading L 0) c)).val =
      algebraMap (MvPolynomial (Fin 2) L) (Localization.Away (num L)) (MvPolynomial.C c) := by
    change Localization.mk (MvPolynomial.C c) (1 : Submonoid.powers (num L)) = _
    exact Localization.mk_one_eq_algebraMap _
  rw [infinityHom, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply, he,
    IsLocalization.lift_eq]
  exact MvPolynomial.eval_C _

theorem infinity_ratio :
    infinityHom L (Away.isLocalizationElem (num_degree L) (denom_degree L)) = 0 := by
  unfold Away.isLocalizationElem
  rw [infinityHom, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply,
    Away.val_mk, Localization.mk_eq_mk', IsLocalization.lift_mk'_spec]
  simp [evalInfinity, denom]

end Canonical
open Canonical

/-- The rational point [1 : 0]. -/
def infinity : base L ⟶ P1 L :=
  Spec.map (CommRingCat.ofHom (infinityHom L)) ≫
    Proj.awayι (grading L) (num L) (num_degree L) Nat.zero_lt_one

theorem infinity_over : infinity L ≫ (canonicalLine L).toBase = 𝟙 (base L) := by
  change infinity L ≫ structureMap L = 𝟙 (base L)
  unfold infinity structureMap P1 base
  rw [Category.assoc, ← Category.assoc (Proj.awayι ..), Proj.awayι_toSpecZero,
    ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext c : 2
  exact infinity_constant L c

theorem infinity_outside (x : base L) :
    infinity L x ∉ Set.range (canonicalLine L).chart := by
  rintro ⟨y, e⟩
  have h : infinity L x ∈ Proj.basicOpen (grading L) (denom L) := by
    rw [← e, ← Proj.opensRange_awayι _ _ (denom_degree L) Nat.zero_lt_one]
    exact Set.mem_range.mpr ⟨Spec.map (chartEquiv L).toCommRingCatIso.hom y, rfl⟩
  let z := Spec.map (CommRingCat.ofHom (infinityHom L)) x
  change z ∈ Proj.awayι (grading L) (num L) (num_degree L) Nat.zero_lt_one ⁻¹ᵁ
    Proj.basicOpen (grading L) (denom L) at h
  rw [Proj.awayι_preimage_basicOpen (grading L) (num_degree L) Nat.zero_lt_one
    (denom_degree L) Nat.zero_lt_one] at h
  apply (PrimeSpectrum.mem_basicOpen _ z).mp h
  change infinityHom L _ ∈ x.asIdeal
  rw [infinity_ratio]
  exact Ideal.zero_mem _

theorem infinity_ne_atPoint (r : L) : infinity L ≠ (canonicalLine L).atPoint r := by
  intro h
  let z : PrimeSpectrum L := ⟨⊥, Ideal.isPrime_bot⟩
  apply infinity_outside L z
  rw [h]
  exact Set.mem_range.mpr ⟨evalPoint r z, rfl⟩

end ZeroMain
