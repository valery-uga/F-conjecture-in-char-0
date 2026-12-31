import CRTLatticeMeshBounds

/-!
# A common multiplier mesh for all boxes of a prescribed height

Use radius C⁻⁶ in the complex coordinates of the reference box and
C⁻² in the finite coordinates. For a finite prime of characteristic l,
the contracting element is l and the initial radius is the absolute
value of l^C. These choices are independent of the target centers.
-/
open scoped Classical NumberField
open NumberField RationalSections
open RationalSections.Localization (placeMap norm_placeMap prime_test)
open ConcreteF.TriEnergy.Residual
noncomputable section
namespace ConcreteF.CRT.Lattice
set_option exponentiation.threshold 2048
set_option maxRecDepth 3900
set_option maxHeartbeats 1200000
attribute [local irreducible] ConcreteF.dimD

variable {C : ℕ}
theorem budget100 (hc : primeP ≤ C) : 100 ≤ C :=
  (show 100 ≤ 2^816 by decide +kernel).trans (primeP_large.le.trans hc)

theorem budget_real (hc : primeP ≤ C) : (100:ℝ) ≤ C := by exact_mod_cast budget100 hc

theorem budget_pos (hc : primeP ≤ C) : 0 < (C:ℝ) := by
  exact Nat.cast_pos.mpr (primeP_prime.pos.trans_le hc)

def uniformizerStep (v : Place) : Local v := placeMap (.inr v) (charAt v)

theorem uniformizerStep_nonzero (v : Place) : uniformizerStep v ≠ 0 :=
  (map_ne_zero _).mpr (Nat.cast_ne_zero.mpr (charAt_pos v).ne')

theorem uniformizerStep_lt_one (v : Place) : ‖uniformizerStep v‖ < 1 := by
  have h := (prime_test v (charAt v : 𝓞 Ground)).mpr (charAt_mem v)
  rw [map_natCast] at h
  rw [uniformizerStep,norm_placeMap]
  exact h

theorem contraction_bound (v : Place) (hc : primeP ≤ C) :
    ‖uniformizerStep v ^ C‖ ≤ (C:ℝ)⁻¹ := by
  have p := budget_pos hc
  have mem : (charAt v : 𝓞 Ground)^C ∈ v.asIdeal ^ C :=
    Ideal.pow_mem_pow (charAt_mem v) _
  have h := (norm_le_iff_mem v C _).mpr mem
  rw [map_pow,map_natCast,map_pow] at h
  rw [norm_pow,uniformizerStep,norm_placeMap]
  have hi : C ≤ Ideal.absNorm v.asIdeal ^ C :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left
      (NumberField.HeightOneSpectrum.one_lt_absNorm v) _)
  exact h.trans (inv_anti₀ p (by exact_mod_cast hi))

private theorem arch_radius (hc : primeP ≤ C) :
    ((C:ℝ)^6)⁻¹ ≤ ((C:ℝ)^3)⁻¹ * (C:ℝ)⁻¹ / ((C:ℝ)+(C:ℝ)⁻¹) := by
  have pc := budget_pos hc
  have lower := budget_real hc
  have small : (C:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [lower])
  have h : (C:ℝ) + (C:ℝ)⁻¹ ≤ (C:ℝ)^2 := by nlinarith only [lower, small]
  rw [le_div_iff₀ (by positivity : 0 < (C:ℝ)+(C:ℝ)⁻¹)]
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ ((C:ℝ)^6)⁻¹)).trans_eq
    (by field_simp)

def modelMesh (P : Finset Place) (hc : primeP ≤ C) : Mesh P := by
  have cp := budget_pos hc
  have big := budget_real hc
  have lo : (1:ℝ) < C := by linarith only [big]
  refine {
    a := ((C:ℝ)^3)⁻¹
    N := C^3
    e := fun _ => ((C:ℝ)^6)⁻¹
    b := fun _ => ((C:ℝ)^4)⁻¹
    B := fun _ => (C:ℝ)
    U := fun _ => 2*(C:ℝ)
    m := fun _ => (C:ℝ)⁻¹
    E := fun _ => ((C:ℝ)^2)⁻¹
    V := fun _ => 2*(C:ℝ)
    u := fun v => uniformizerStep v.val ^ C
    g := fun v => uniformizerStep v.val
    ha := by positivity
    ha' := ?_
    he := fun _ => by positivity
    he' := fun _ => arch_radius hc
    hm := fun _ => by positivity
    hb := fun _ => by positivity
    hb' := fun _ => le_of_eq (by field_simp)
    hE := fun _ => by positivity
    hE' := fun _ => inv_lt_one_of_one_lt₀ (one_lt_pow₀ lo (by decide))
    hu := fun _ => pow_ne_zero _ (uniformizerStep_nonzero _)
    hg := fun _ => uniformizerStep_nonzero _
    cont := fun _ => uniformizerStep_lt_one _
    count := by rw [Nat.cast_pow,mul_inv_cancel₀ (by positivity : (C:ℝ)^3 ≠ 0)] }
  rw [← one_div]
  exact one_div_lt_one_div_of_lt (by norm_num) ((show (10:ℝ) < 100 by norm_num).trans_le
    (big.trans (le_self_pow₀ lo.le (by decide))))

variable {P : Finset Place}

theorem model_admits (hc : primeP ≤ C)
    {c : ComplexArch} {R : InfinitePlace Ground → ℝ} {d : Locals P} {S : ↥P → ℝ}
    (hR : ∀ i, 0 < R i) (hS : ∀ v, 0 < S v)
    (ac : ∀ i, ‖c i‖ ≤ C) (ar : ∀ i, R i ≤ C) (ai : ∀ i, (R i)⁻¹ ≤ C)
    (fc : ∀ v, ‖d v‖ ≤ C) (fr : ∀ v, S v ≤ C) (fi : ∀ v, (S v)⁻¹ ≤ C) :
    (modelMesh P hc).Admits c R d S := by
  have pc := budget_pos hc
  have left (i) : (C:ℝ)⁻¹ ≤ R i :=
    (inv_anti₀ (inv_pos.mpr (hR i)) (ai i)).trans_eq (inv_inv _)
  have right (v) : (C:ℝ)⁻¹ ≤ S v :=
    (inv_anti₀ (inv_pos.mpr (hS v)) (fi v)).trans_eq (inv_inv _)
  refine ⟨ac,left,fun i => ?_,fun v => ?_,fun v => ?_,
    fun v => (contraction_bound _ hc).trans (right v)⟩
  · change _ ≤ (2:ℝ)*C
    rw [two_mul]
    exact add_le_add (ac _) (ar _)
  · change ((C:ℝ)^2)⁻¹ * ‖d v‖ ≤ _
    refine (mul_le_mul_of_nonneg_left (fc v) (by positivity : 0 ≤ ((C:ℝ)^2)⁻¹)).trans ?_
    exact le_trans (le_of_eq (by field_simp)) (right v)
  · change _ ≤ (2:ℝ)*C
    rw [two_mul]
    exact add_le_add (fc _) (fr _)

theorem model_error (hc : primeP ≤ C) (card : P.card ≤ C)
    {t : ℝ} (pt : 0 < t) (tol : t⁻¹ ≤ C) :
    (26*Fintype.card (InfinitePlace Ground) + 2*Fintype.card ↥P) * (modelMesh P hc).a ≤ t := by
  have d := count_complex
  unfold dimD at d
  have size : Fintype.card (InfinitePlace Ground) ≤ C := by omega
  rw [Fintype.card_coe]
  have h : 26*(Fintype.card (InfinitePlace Ground):ℝ) + 2*(P.card:ℝ) ≤ 28*C := by
    exact_mod_cast (show 26*Fintype.card (InfinitePlace Ground)+2*P.card ≤ 28*C by omega)
  have big := budget_real hc
  have pc := budget_pos hc
  change _ * ((C:ℝ)^3)⁻¹ ≤ t
  apply le_trans _ ((inv_anti₀ (inv_pos.mpr pt) tol).trans_eq (inv_inv _))
  refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ ((C:ℝ)^3)⁻¹)).trans ?_
  field_simp
  linarith only [big]

#print axioms modelMesh
#print axioms model_admits
#print axioms model_error
end ConcreteF.CRT.Lattice
