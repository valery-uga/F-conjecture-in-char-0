import MoveVertexBudget

/-!
# Converting the triangle loss to the integer input of the scalar construction

For each r the tolerance is the reciprocal of an explicit power of four.
Multiplication of its denominator by 256 accounts for the definition
of η. The result covers the input chart and fits in one E step.
-/
open ExplicitCurve (P E)
open ConcreteF.MoveVertex (repeats exponent tolerance tolerance_pos exponent_le)
noncomputable section
namespace ConcreteF.RayInitial

def unitSize (r : ℕ) := 256*4^exponent r

theorem unit_ge (r : ℕ) : 256 ≤ unitSize r :=
  Nat.le_mul_of_pos_right _ (by positivity)

theorem unit_chart {r : ℕ} (hr : 100 ≤ r) : 4*r+repeats r+22 ≤ unitSize r := by
  have t : 8*(repeats r)^4*r ≤ 4^exponent r := by
    have e := Nat.le_pow_clog (by decide : 1 < 2) (8 * (repeats r)^4 * r)
    exact e.trans ((Nat.pow_le_pow_left (by decide : 2 ≤ 4) _).trans
        (Nat.pow_le_pow_right (by decide) (by unfold exponent; omega)))
  have p : 0 < repeats r := by unfold repeats; omega
  have q : r ≤ 8*(repeats r)^4*r := Nat.le_mul_of_pos_left _ (by positivity)
  have d := q.trans t
  unfold repeats unitSize
  omega

theorem unit_price {r : ℕ} (hr : 100 ≤ r) : unitSize r ≤ P r := by
  have p : 0 < r := by omega
  have k : 1 ≤ r^10 := Nat.pow_pos p
  have n := Nat.mul_le_mul_right (r^10) hr
  have h : 8+2*exponent r ≤ r^20 := by
    refine le_trans ?_ (Nat.pow_le_pow_right p (by decide : 11 ≤ 20))
    rw [pow_succ']
    have e := exponent_le hr
    omega
  calc
    _ = 2^(8+2*exponent r) := by rw [pow_add,pow_mul]; rfl
    _ ≤ 2^(r^20) := Nat.pow_le_pow_right (by decide) h
    _ ≤ 2^(2^(r^20)) := Nat.lt_two_pow_self.le
    _ ≤ P r := Nat.lt_two_pow_self.le

theorem unit_le {r : ℕ} (hr : 100 ≤ r) : unitSize r ≤ E r :=
  (unit_price hr).trans (Budget.ground_le_E _)

theorem unit_rate (r : ℕ) : tolerance r / 256 = (unitSize r:ℝ)⁻¹ := by
  unfold tolerance unitSize
  push_cast
  rw [div_eq_mul_inv,mul_inv_rev]

theorem unit_bound {r : ℕ} (hr : 100 ≤ r) :
    256 ≤ unitSize r ∧ 4*r+repeats r+22 ≤ unitSize r ∧ unitSize r ≤ E r ∧
    0 < tolerance r ∧ tolerance r ≤ 1 ∧ tolerance r / 256 = (unitSize r:ℝ)⁻¹ :=
  ⟨unit_ge r,unit_chart hr,unit_le hr,tolerance_pos r,
    inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4)),unit_rate r⟩

#print axioms unit_price
#print axioms unit_bound
end ConcreteF.RayInitial
