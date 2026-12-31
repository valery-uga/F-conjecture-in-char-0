import ObserveCounts

/-! Explicit sample sizes for P. The outer precision is a = 1/t. -/
open scoped Classical
open ConcreteF.Final ConcreteF.CRT
open ExplicitCurve (E P)
noncomputable section
namespace ConcreteF.Windows.Observe.Counts
set_option maxHeartbeats 900000
set_option maxRecDepth 4600
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

variable {t : ℕ}

theorem root (big : primeP ≤ t) :
    Real.sqrt (sample t:ℝ)⁻¹ + 7 * Real.sqrt (error t) ≤ deviation t := by
  have hp : 0 < digits t := (primeP_prime.pos.trans_le big).trans_le (order big).1
  unfold error sample deviation
  push_cast
  rw [Real.sqrt_inv,Real.sqrt_sq (by positivity)]
  exact le_of_eq (by field_simp; ring)

theorem steps_price (big : primeP ≤ t) : 120 ≤ (steps t:ℝ)*(error t/2)^2 := by
  have h := (order big).2.1
  unfold steps error
  push_cast
  exact le_of_eq (by field_simp; ring)

theorem test_price (big : primeP ≤ t) :
    12 ≤ error t * directions t ∧ 36*(directions t:ℝ)^3 ≤ error t*(powers t + 1:ℝ) := by
  have hs := (order big).2.1
  constructor
  · unfold error directions
    push_cast
    exact le_of_eq (by field_simp)
  unfold error powers
  push_cast
  rw [←div_eq_inv_mul,le_div_iff₀ (by positivity)]
  exact le_add_of_nonneg_right zero_le_one

theorem small_errors (big : primeP ≤ t) :
    deviation t ≤ loss t ∧ 200*(1+(loss t)⁻¹)*error t ≤ loss t ∧
    18*(deviation t)^2/(loss t)^2 ≤ loss t := by
  have hi : (100:ℝ) ≤ t := by exact_mod_cast Regular.p100 big
  have hp : (0:ℝ) < t := by linarith
  have low : (t:ℝ) ≤ digits t := by exact_mod_cast (order big).1
  have pos := hp.trans_le low
  have b : 100*(t:ℝ)^2 ≤ digits t := by exact_mod_cast (bounds big).2.2.1
  have sq : 100*(t:ℝ)^3 ≤ (digits t:ℝ)^2 := by
    rw [pow_succ,←mul_assoc,pow_two (digits t:ℝ)]
    exact mul_le_mul b low hp.le pos.le
  unfold loss deviation error
  refine ⟨inv_anti₀ hp low,?_,?_⟩
  · rw [inv_inv,sample]
    push_cast
    rw [←div_eq_mul_inv,←one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    nlinarith only [sq, mul_le_mul_of_nonneg_right hi (sq_nonneg (t:ℝ)),hi,
      show (t:ℝ) ≤ (t:ℝ)^2 by nlinarith]
  rw [inv_pow,inv_pow,div_inv_eq_mul,mul_right_comm,←div_eq_mul_inv,←one_div]
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  nlinarith only [sq,show 0 ≤ (t:ℝ)^3 by positivity]

#print axioms small_errors
end ConcreteF.Windows.Observe.Counts
