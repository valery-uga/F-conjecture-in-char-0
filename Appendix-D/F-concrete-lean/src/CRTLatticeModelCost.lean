import CRTLatticeModel

/-!
# Uniform cost of the product refinement, including both scales and their inverses

The rational prime under a selected place may be ramified. The estimate
on its inverse therefore uses the full field degree and not just the
first power of the residue cardinal.
-/

open scoped Classical NumberField
open NumberField RationalSections ExplicitCurve
open RationalSections.Localization (norm_placeMap)
open ConcreteF.TriEnergy.Residual
noncomputable section
namespace ConcreteF.CRT.Lattice
set_option exponentiation.threshold 2048
set_option maxRecDepth 3900
set_option maxHeartbeats 1600000
attribute [local irreducible] ConcreteF.dimD

variable {C : ℕ}

theorem model_clock (hc : primeP ≤ C) :
    2*C ≤ E C ∧ 10*C^13 ≤ E C ∧ C^2*(C^dimD)^(C+C^3) ≤ E C ∧ C^6 ≤ E C := by
  have large := budget100 hc
  have two : 2 ≤ C := by omega
  have z := Within.start two (Nat.le_refl C)
  have small (n : ℕ) (h : n ≤ 100) := Within.start two (h.trans large)
  have A := (small 2 (by decide)).mul z
  have B := (small 10 (by decide)).mul (z.pow (small 13 (by decide)))
  have D := (z.pow (small 2 (by decide))).mul ((z.pow (dimWithin hc)).pow
    (z.add (z.pow (small 3 (by decide)))))
  have E' := z.pow (small 6 (by decide))
  exact ⟨A.pay (Nat.le_trans (by decide) large),B.pay (Nat.le_trans (by decide) large),
    D.pay (Nat.le_trans (by decide) large),E'.pay (Nat.le_trans (by decide) large)⟩

theorem prime_inverse {v : Place} (cap : Ideal.absNorm v.asIdeal ≤ C) :
    ‖uniformizerStep v‖⁻¹ ≤ (C:ℝ)^dimD := by
  have bound := finite_inverse_nat v (charAt_pos v)
  rw [ground_dim] at bound
  rw [uniformizerStep,norm_placeMap]
  exact bound.trans (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (Nat.cast_le.mpr ((residue_char_le v).trans cap)) _)

variable {P : Finset Place}
theorem model_threshold (hc : primeP ≤ C) (cap : ∀ v ∈ P, Ideal.absNorm v.asIdeal ≤ C)
    (v : ↥P) :
    ((modelMesh P hc).E v * (modelMesh P hc).threshold v)⁻¹ ≤ (E C:ℝ) := by
  have bound := prime_inverse (cap v.val v.property)
  change (((C:ℝ)^2)⁻¹ * (‖uniformizerStep v.val ^ C‖ *
    ‖uniformizerStep v.val‖^(C^3)))⁻¹ ≤ (E C:ℝ)
  rw [mul_inv,inv_inv,norm_pow,← pow_add,← inv_pow]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) bound (C+C^3))
    (sq_nonneg (C:ℝ))).trans ?_
  exact_mod_cast (model_clock hc).2.2.1

theorem model_UV (hc : primeP ≤ C) : (2:ℝ)*C ≤ E C := by
  exact_mod_cast (model_clock hc).1

theorem model_grid_eq (P : Finset Place) (hc : primeP ≤ C) (v : InfinitePlace Ground) :
    archGrid (modelMesh P hc) v = (10*(C:ℝ)^13)⁻¹ := by
  have pos := budget_pos hc
  change ((C:ℝ)^3)⁻¹ * ((C:ℝ)^6)⁻¹ * ((C:ℝ)^4)⁻¹ / 10 = _
  field_simp

theorem model_grid (P : Finset Place) (hc : primeP ≤ C) (v : InfinitePlace Ground) :
    archGrid (modelMesh P hc) v ≤ (E C:ℝ) := by
  have one : (1:ℝ) ≤ C := (by norm_num : (1:ℝ) ≤ 100).trans (budget_real hc)
  rw [model_grid_eq]
  exact (inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le
    (by norm_num) (one_le_pow₀ one))).trans (one.trans (Nat.cast_le.mpr (E.grows _)))

theorem model_grid_inv (P : Finset Place) (hc : primeP ≤ C) (v : InfinitePlace Ground) :
    (archGrid (modelMesh P hc) v)⁻¹ ≤ (E C:ℝ) := by
  rw [model_grid_eq,inv_inv]
  exact_mod_cast (model_clock hc).2.1

theorem model_reference (P : Finset Place) (hc : primeP ≤ C) :
    (∀ i, ((modelMesh P hc).e i)⁻¹ ≤ (E C:ℝ)) ∧
    (∀ i, ((modelMesh P hc).E i)⁻¹ ≤ (E C:ℝ)) := by
  have bound : (C:ℝ)^6 ≤ (E C:ℝ) := by exact_mod_cast (model_clock hc).2.2.2
  have one : (1:ℝ) ≤ C := (by norm_num : (1:ℝ) ≤ 100).trans (budget_real hc)
  constructor
  · intro i
    change (((C:ℝ)^6)⁻¹)⁻¹ ≤ _
    rw [inv_inv]; exact bound
  intro i
  change (((C:ℝ)^2)⁻¹)⁻¹ ≤ _
  rw [inv_inv]
  exact (pow_le_pow_right₀ one (by decide : 2 ≤ 6)).trans bound

def modelNet (hc : primeP ≤ C) (cap : ∀ v ∈ P, Ideal.absNorm v.asIdeal ≤ C) :
    (modelMesh P hc).Net :=
  meshNet (modelMesh P hc) (hc.trans (E.grows C)) (fun v hv => (cap v hv).trans (E.grows C))
    (fun _ => model_UV hc) (model_threshold hc cap)

theorem model_card (hc : primeP ≤ C) (cap : ∀ v ∈ P, Ideal.absNorm v.asIdeal ≤ C) :
    Fintype.card ((modelMesh P hc).Index (modelNet hc cap)) ≤ E (E (netDepth (E C))) :=
  mesh_size_budget (modelMesh P hc) (hc.trans (E.grows C)) (fun v hv => (cap v hv).trans (E.grows C))
    (fun _ => model_UV hc) (model_threshold hc cap)
    (fun _ => model_UV hc) (model_grid_inv P hc)

theorem model_multipliers (hc : primeP ≤ C) (T : (modelMesh P hc).Net)
    (cap : ∀ v ∈ P, Ideal.absNorm v.asIdeal ≤ C) (s : (modelMesh P hc).Index T) :
    Capped (meshIdele (modelMesh P hc) T s).val (E (E C)) ∧
    Capped ((meshIdele (modelMesh P hc) T s)⁻¹).val (E C) :=
  mesh_norm (modelMesh P hc) (hc.trans (E.grows C)) T s
    (fun _ => model_UV hc) (model_grid P hc) (model_grid_inv P hc)
    (fun _ => model_UV hc) (model_threshold hc cap)

theorem model_split (hc : primeP ≤ C) (card : P.card ≤ C)
    (cap : ∀ v ∈ P, Ideal.absNorm v.asIdeal ≤ C) {t : ℝ} (pt : 0 < t) (tol : t⁻¹ ≤ C)
    {c : ComplexArch} {R : InfinitePlace Ground → ℝ} {d : Locals P} {S : ↥P → ℝ}
    (hR : ∀ i, 0 < R i) (hS : ∀ v, 0 < S v)
    (ac : ∀ i, ‖c i‖ ≤ C) (ar : ∀ i, R i ≤ C) (ai : ∀ i, (R i)⁻¹ ≤ C)
    (fc : ∀ v, ‖d v‖ ≤ C) (fr : ∀ v, S v ≤ C) (fi : ∀ v, (S v)⁻¹ ≤ C) :
    Split t (fun s x => meshIdele (modelMesh P hc) (modelNet hc cap) s • x)
      (box c R d S hS) (modelMesh P hc).reference :=
  mesh_split (modelMesh P hc) (modelNet hc cap) hS (model_admits hc hR hS ac ar ai fc fr fi)
    (model_error hc card pt tol)

#print axioms model_card
#print axioms model_multipliers
#print axioms model_split
end ConcreteF.CRT.Lattice
