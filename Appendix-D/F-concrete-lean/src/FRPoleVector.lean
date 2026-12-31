import FRMomEnergyVec
import FRAvg

/-!
# Small mass of an event with disjoint translates

All rows carry the exact table weights. The transported event is allowed
to leave the original finite core. A squared Cauchy inequality compares
the mass at a given level with the sum of translate energies. For
finitely supported functions, the summability premise follows from the
finite list of supporting positions.
-/

open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.TriEnergy
noncomputable section
namespace ConcreteF.Table

variable {k : Type*} [Field k] (T : Table k)

def energyOn (E : T.Active → Prop) (f : T.Point → ℝ) :=
  ∑ i, T.wt i * flag (E i) * f (row T T.core i)^2

def distributed {A : Type*} (g : A → Posn k) (E : T.Active → Prop) :=
  ∀ a b i j, E i → E j →
    T.act (g a)⁻¹ (row T T.core i) = T.act (g b)⁻¹ (row T T.core j) → a = b

def squareFinite (f : T.Point → ℝ) := Summable (fun i => T.vol i * f i ^ 2)

theorem squareFinite_of_support {f : T.Point → ℝ}
    (U : Finset (Posn k)) (supp : ∀ i, i.1 ∉ U → f i = 0) : T.squareFinite f := by
  apply summable_of_ne_finset_zero (s := Finset.univ.image (row T U))
  intro i hi
  have hu : i.1 ∉ U := fun h =>
    hi (Finset.mem_image.mpr ⟨(⟨i.1,h⟩,i.2), Finset.mem_univ _, rfl⟩)
  rw [supp i hu]
  simp

theorem squareFinite_sub_shift {f : T.Point → ℝ} (hf : T.squareFinite f) (g : Posn k) :
    T.squareFinite (shift T g f - f) := by
  have sf : Summable (fun i => T.vol i * (shift T g f i)^2) := by
    have h := Summable.comp_injective hf (T.act g⁻¹).injective
    simpa only [Function.comp_def,T.vol_act,shift] using h
  have w (i : T.Point) : 0 ≤ T.vol i := div_nonneg (T.nn _) (Nat.cast_nonneg _)
  refine Summable.of_nonneg_of_le (fun i => mul_nonneg (w i) (sq_nonneg _)) ?_
    ((sf.add hf).mul_left 2)
  intro i
  simp only [Pi.sub_apply]
  rw [← mul_add, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (w i)
  nlinarith [sq_nonneg (shift T g f i + f i)]

variable {A : Type*} [Fintype A]

theorem energyOn_le (E : T.Active → Prop) {f : T.Point → ℝ} (hf : T.squareFinite f) :
    T.energyOn E f ≤ sqNorm T f := by
  let U := Finset.univ.image (row T T.core)
  have q := Summable.sum_le_tsum U (fun i _ =>
    mul_nonneg (show 0 ≤ T.vol i from div_nonneg (T.nn _) (Nat.cast_nonneg _))
      (sq_nonneg (f i))) hf
  unfold U at q
  rw [Finset.sum_image (row_injective T T.core).injOn] at q
  refine le_trans ?_ q
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (T.wt_nn i) (flag_le _))
    (sq_nonneg _)

/-- A single use of the norm bound for an entire disjoint family. -/
theorem energy_disjoint (E : T.Active → Prop) {f : T.Point → ℝ} (hf : T.squareFinite f)
    (g : A → Posn k) (h : T.distributed g E) :
    (∑ a, T.energyOn E (shift T (g a) f)) ≤ sqNorm T f := by
  let x : A × T.Active → T.Point := fun q => T.act (g q.1)⁻¹ (row T T.core q.2)
  let U := Finset.univ.filter fun q : A × T.Active => E q.2
  have inj : Set.InjOn x (U : Set (A × T.Active)) := by
    rintro ⟨a,i⟩ hi ⟨b,j⟩ hj e
    have eq : a = b := h a b i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 e
    subst b
    exact Prod.ext rfl (row_injective T T.core ((T.act (g a)⁻¹).injective e))
  have q := Summable.sum_le_tsum (U.image x) (fun i _ =>
    mul_nonneg (show 0 ≤ T.vol i from div_nonneg (T.nn _) (Nat.cast_nonneg _))
      (sq_nonneg (f i))) hf
  rw [Finset.sum_image inj] at q
  refine le_trans ?_ q
  unfold U
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  apply le_of_eq
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
  simp only [x, T.vol_act, shift, flag, mul_ite, ite_mul, zero_mul, mul_one, mul_zero]
  rfl

theorem disjoint_level (E : T.Active → Prop) (f : T.Point → ℝ) (hf : T.squareFinite f)
    (norm : sqNorm T f ≤ 1) (g : A → Posn k) (disj : T.distributed g E)
    {σ b : ℝ} (s : 0 < σ) (p : 0 < b) (sm : b ≤ 1)
    (many : 16 ≤ Fintype.card A * (σ^2 * b^2))
    (drift : ∀ a, sqNorm T (shift T (g a) f - f) ≤ (σ*b/4)^2)
    (level : ∀ i, E i → σ ≤ f (row T T.core i)) :
    mass T.wt E ≤ b := by
  have step (a : A) : σ^2 * mass T.wt E ≤
      2 * T.energyOn E (shift T (g a) f) + 2 * (σ*b/4)^2 := by
    have move := (T.energyOn_le E (T.squareFinite_sub_shift hf (g a))).trans (drift a)
    refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left move (by norm_num : (0:ℝ) ≤ 2)))
    rw [mass,energyOn,energyOn,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : E i
    · simp only [flag_true hi, mul_one, Pi.sub_apply]
      rw [mul_comm (σ^2),mul_left_comm 2,mul_left_comm 2,←mul_add]
      apply mul_le_mul_of_nonneg_left _ (T.wt_nn i)
      have l := level i hi
      nlinarith [sq_nonneg (2 * shift T (g a) f (row T T.core i) - f (row T T.core i))]
    simp [hi]
  have all := Finset.sum_le_sum (s := Finset.univ) (fun a _ => step a)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at all
  have n : (0:ℝ) < Fintype.card A := by
    by_contra! h
    have z := (Nat.cast_nonneg (α := ℝ) (Fintype.card A)).antisymm h
    rw [← z] at many
    linarith
  apply (mul_le_mul_iff_right₀ (mul_pos n (sq_pos_of_pos s))).mp
  have h := (T.energy_disjoint E hf g disj).trans norm
  calc
    _ = (Fintype.card A : ℝ) * (σ^2 * mass T.wt E) := by ring
    _ ≤ _ := all
    _ ≤ (Fintype.card A : ℝ) * σ^2 * b^2 := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)

theorem disjoint_cover (E : T.Active → Prop) (f : T.Point → ℝ) (hf : T.squareFinite f)
    (norm : sqNorm T f ≤ 1) (g : A → Posn k) (disj : T.distributed g E)
    {σ b : ℝ} (s : 0 < σ) (p : 0 < b) (sm : b ≤ 1)
    (many : 16 ≤ Fintype.card A * (σ^2 * b^2))
    (drift : ∀ a, sqNorm T (shift T (g a) f - f) ≤ (σ*b/4)^2)
    (miss : mass T.wt (fun i => E i ∧ f (row T T.core i) < σ) ≤ b) :
    mass T.wt E ≤ 2*b := by
  let low (i : T.Active) := E i ∧ f (row T T.core i) < σ
  let high (i : T.Active) := E i ∧ σ ≤ f (row T T.core i)
  have u : T.distributed g high :=
    fun a b i j hi hj => disj a b i j hi.1 hj.1
  have h := T.disjoint_level high f hf norm g u s p sm many drift (fun _ h => h.2)
  rw [two_mul]
  refine le_trans ?_ ((mass_union_le T.wt_nn low high).trans (add_le_add miss h))
  exact mass_mono T.wt_nn fun i hi => (lt_or_ge (f (row T T.core i)) σ).imp
    (fun v => ⟨hi,v⟩) (fun v => ⟨hi,v⟩)

#print axioms disjoint_cover
#print axioms squareFinite_of_support
#print axioms squareFinite_sub_shift
#print axioms energy_disjoint
#print axioms disjoint_level
end ConcreteF.Table
