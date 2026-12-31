import JointAverage

/-! # Thresholds, prescribed drifts and number of averaging levels -/
open scoped Classical
noncomputable section
namespace ConcreteF.JointWindow
set_option maxHeartbeats 1120000

def factor (β τ : ℝ) : ℝ := ⌈(16/(β*τ^2))^2⌉₊
def level (β τ : ℝ) : ℝ := τ/(2*factor β τ)
def closeness (β τ η : ℝ) := min (factor β τ)⁻¹ (min (β*τ^2/(16*(factor β τ+2))) η)
def step (β τ η : ℝ) := closeness β τ η/5
def input (β τ η : ℝ) := (step β τ η)^2
def steps (β τ η : ℝ) := ⌈(input β τ η)⁻¹⌉₊ + 1
def shrink (β τ η v : ℝ) := inner v (steps β τ η)
def budget (β τ η : ℝ) (d : ℕ) := cost d (steps β τ η)

structure Valid (β τ η : ℝ) : Prop where
  pos : 0 < β
  small : β ≤ 1
  positive : 0 < τ
  unit : τ ≤ 1
  drift : 0 < η
  top : η ≤ 1

variable {β τ η v : ℝ}

namespace Valid
variable (p : Valid β τ η)
include p

theorem lower : 1 ≤ factor β τ := by
  have hm : β*τ^2 ≤ 1 := mul_le_one₀ p.small (sq_nonneg _) (pow_le_one₀ p.positive.le p.unit)
  have a := p.pos
  have b := p.positive
  have l : 1 ≤ 16/(β*τ^2) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  exact (one_le_pow₀ l).trans (Nat.le_ceil _)

theorem factor_pos : 0 < factor β τ := zero_lt_one.trans_le p.lower

theorem smaller : level β τ ≤ τ := by
  have le := p.lower
  exact div_le_self p.positive.le (by linarith)

theorem level_pos : 0 < level β τ := by
  have := p.factor_pos
  have := p.positive
  unfold level
  positivity

theorem step_pos : 0 < step β τ η := by
  have := p.pos
  have := p.positive
  have := p.drift
  have := p.factor_pos
  unfold step closeness
  positivity

omit p in
theorem step_le : 5 * step β τ η ≤ η := by
  have a := (min_le_right (factor β τ)⁻¹ (min (β*τ^2/(16*(factor β τ+2))) η)).trans
    (min_le_right _ _)
  unfold step closeness
  linarith only [a]

theorem step_unit : step β τ η ≤ 1 := by linarith only [step_le (β:=β) (τ:=τ) (η:=η),p.top]
theorem step_move : 4 * step β τ η ≤ η := by linarith only [p.step_pos,step_le (β:=β) (τ:=τ) (η:=η)]
theorem prior : 0 < input β τ η := pow_pos p.step_pos _
theorem input_le : input β τ η ≤ η :=
  (pow_le_of_le_one p.step_pos.le p.step_unit (by decide : (2:ℕ) ≠ 0)).trans
    (by linarith only [p.step_pos,step_le (β:=β) (τ:=τ) (η:=η)])

theorem enough : 1 < (steps β τ η:ℝ)*(step β τ η)^2 := by
  have h : (input β τ η)⁻¹ < (steps β τ η:ℝ) := by
    rw [steps,Nat.cast_add,Nat.cast_one]
    exact (Nat.le_ceil _).trans_lt (lt_add_one _)
  exact (inv_mul_cancel₀ p.prior.ne').symm.trans_lt (mul_lt_mul_of_pos_right h p.prior)

omit p in
theorem shrink_pos (hv : 0 < v) : 0 < shrink β τ η v := inner_pos hv _
omit p in
theorem shrink_le (hv : 0 < v) : shrink β τ η v ≤ v := inner_le hv _

theorem clip :
    2/τ^2 * (Real.sqrt ((factor β τ)⁻¹ + 4*step β τ η) +
      (2+factor β τ)*(4*step β τ η)) < β := by
  have hp := p.pos
  have tp := p.positive
  have fp := p.factor_pos
  have sp := p.step_pos
  have h : (factor β τ)⁻¹ ≤ (β*τ^2/16)^2 := by
    have t : (16/(β*τ^2))^2 ≤ factor β τ := Nat.le_ceil _
    apply (inv_anti₀ (by positivity) t).trans_eq
    rw [← inv_pow,inv_div]
  have a : 4*step β τ η ≤ (factor β τ)⁻¹ := by
    have m : closeness β τ η ≤ (factor β τ)⁻¹ := min_le_left _ _
    rw [step] at sp ⊢
    linarith only [sp,m]
  have b : (2+factor β τ)*(4*step β τ η) ≤ β*τ^2/16 := by
    have m : closeness β τ η ≤ β*τ^2/(16*(factor β τ+2)) :=
      (min_le_right _ _).trans (min_le_left _ _)
    have g : 4*step β τ η ≤ β*τ^2/(16*(factor β τ+2)) := by
      rw [step] at sp ⊢
      linarith only [sp,m]
    linarith only [(le_div_iff₀ (by positivity : 0 < 16*(factor β τ+2))).mp g]
  have sq : Real.sqrt ((factor β τ)⁻¹ + 4*step β τ η) ≤ 2*(β*τ^2/16) := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by linarith only [a,h, sq_nonneg (β*τ^2/16)]⟩
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity : (0:ℝ) < τ^2)]
  linarith only [sq,b,show (0:ℝ) < β*τ^2 by positivity]

end Valid
#print axioms Valid.enough
#print axioms Valid.clip
#print axioms Valid.input_le
end ConcreteF.JointWindow
