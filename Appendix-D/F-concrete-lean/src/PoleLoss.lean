import PoleAverage

/-!
# From the variance bound to the loss for missing translates

For each i the exceptional event can be moved onto the ith test with
the entire ith translated list failing. On rows where the original
average exceeds b, the square difference pays for the event.
-/
open scoped Classical BigOperators
open ConcreteF.Final
noncomputable section
namespace ConcreteF.ManyPole

variable {J : Type*} [Fintype J] {N : ℕ}
variable {w : J → ℝ} {b ρ β : ℝ}
variable (A : Fin N → J → Prop) (B : Fin N → Fin N → J → Prop)

def miss (i : Fin N) (x : J) := A i x ∧ ∀ j, ¬B i j x

omit [Fintype J] in theorem pay (hb : 0 < b) (i : Fin N) (x : J) :
    flag (miss A B i x) ≤ flag (A i x) * flag (mean A x ≤ b) +
      (mean A x - mean (B i) x)^2 * (b^2)⁻¹ := by
  have nn : 0 ≤ (mean A x - mean (B i) x)^2 * (b^2)⁻¹ := by positivity
  by_cases he : miss A B i x
  · rw [flag_true he,flag_true he.1,one_mul]
    by_cases hl : mean A x ≤ b
    · rw [flag_true hl]
      exact le_add_of_nonneg_right nn
    have zero : mean (B i) x = 0 := by simp [mean,he.2]
    rw [flag_false hl,zero_add,zero,sub_zero,←div_eq_mul_inv,le_div_iff₀ (by positivity),one_mul]
    exact pow_le_pow_left₀ hb.le (le_of_not_ge hl) _
  rw [flag_false he]
  exact add_nonneg (mul_nonneg (flag_nn _) (flag_nn _)) nn

theorem average_small (pos : ∀ x, 0 ≤ w x) (unit : ∑ x, w x ≤ 1) (hb : 0 < b) :
    (𝔼 i, wgt w (fun x => flag (A i x) * flag (mean A x ≤ b))) ≤ b := by
  rw [← wgt_expect w (fun x i => flag (A i x) * flag (mean A x ≤ b))]
  have e (x) : (𝔼 i, flag (A i x) * flag (mean A x ≤ b)) ≤ b := by
    rw [← Finset.expect_mul]
    change mean A x * _ ≤ _
    by_cases h : mean A x ≤ b
    · rwa [flag_true h,mul_one]
    rw [flag_false h,mul_zero]
    exact hb.le
  refine (wgt_mono pos e).trans ?_
  rw [wgt,← Finset.sum_mul]
  exact mul_le_of_le_one_left hb.le unit

theorem loss (hn : 0 < N) (pos : ∀ x, 0 ≤ w x) (unit : ∑ x, w x ≤ 1)
    (hb : 0 < b) {E : J → Prop}
    (move : ∀ i, mass w E ≤ ρ + mass w (miss A B i))
    (osc : ∀ i, wgt w (fun x => (mean A x - mean (B i) x)^2) ≤ 4*ρ + 2*(N:ℝ)⁻¹) :
    mass w E ≤ ρ + b + (4*ρ+2*(N:ℝ)⁻¹) * (b^2)⁻¹ := by
  let := NeZero.mk hn.ne'
  have point (i) : mass w E ≤
      ρ + wgt w (fun x => flag (A i x) * flag (mean A x ≤ b)) +
      (4*ρ + 2*(N:ℝ)⁻¹) * (b^2)⁻¹ := by
    rw [add_assoc]
    refine (move i).trans (add_le_add_right ?_ _)
    refine (wgt_mono pos (pay A B hb i)).trans ?_
    rw [wgt_add,wgt_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (osc i) (by positivity)) _
  have v := expect_mono point
  simp only [Finset.expect_add_distrib,Fintype.expect_const] at v
  exact v.trans (add_le_add_left (add_le_add_right (average_small A pos unit hb) _) _)

def error (β : ℝ) := β^3/128

theorem price (bp : 0 < β) (b1 : β ≤ 1) (enough : 2 ≤ (N:ℝ)*error β) :
    error β + β/2 + (4*error β + 2*(N:ℝ)⁻¹) * ((β/2)^2)⁻¹ < β := by
  have np : 0 < (N:ℝ) := by
    by_contra! z
    have eq := (Nat.cast_nonneg N (α:=ℝ)).antisymm z
    rw [←eq,zero_mul] at enough
    norm_num at enough
  have low : 2*(N:ℝ)⁻¹ ≤ error β := by
    rw [← div_eq_mul_inv,div_le_iff₀ np,mul_comm]
    exact enough
  have sm : error β ≤ β/128 := by
    unfold error
    gcongr
    exact pow_le_of_le_one bp.le b1 (by decide)
  have eq : (4*error β + error β) * ((β/2)^2)⁻¹ = 5*β/32 := by
    unfold error
    field_simp
    ring
  have u := mul_le_mul_of_nonneg_right (add_le_add_right low (4*error β))
    (show 0 ≤ ((β/2)^2)⁻¹ by positivity)
  rw [eq] at u
  linarith only [bp,sm,u]

#print axioms price
#print axioms loss
end ConcreteF.ManyPole
