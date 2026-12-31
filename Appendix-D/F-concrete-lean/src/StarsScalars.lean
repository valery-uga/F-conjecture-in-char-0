import FRBase

/-!
# Explicit scalar choices in Note H

The integer ceilings specify the numbers of dilations, refinement steps
and shifts. The resulting inequalities are independent of the finite table.
-/
noncomputable section
namespace ConcreteF.Row.Sc

def a (α : ℝ) : ℝ := α / 256
def Θ (α : ℝ) := ⌈100000/(α*(a α)^7)⌉₊
def M (α : ℝ) := ⌈100000*(Θ α:ℝ)/(α*(a α)^2)⌉₊
def N (α : ℝ) := ⌈1000*(M α:ℝ)^3/α⌉₊
def eps (α : ℝ) (n : ℕ) := α*(a α)^10 / (10^12*((n:ℝ)+1)^12)
def b (α : ℝ) (n : ℕ) := 20*(n:ℝ)*eps α n / a α + 2*eps α n
def steps (α : ℝ) (n : ℕ) := 1 + ⌈4*(n:ℝ)/(eps α n)^2⌉₊
def changes (α : ℝ) (n : ℕ) := ⌈4/eps α n⌉₊

variable {α : ℝ} (ha : α ∈ Set.Ioc (0:ℝ) 1)
include ha

theorem a_pos : 0 < a α := div_pos ha.1 (by norm_num)

theorem a_le_one : a α ≤ 1 := by
  rw [a]
  linarith only [ha.2]

theorem a_in : a α ∈ Set.Ioc (0:ℝ) 1 := ⟨a_pos ha,a_le_one ha⟩

theorem alpha_power {i j : ℕ} (le : j ≤ i) :
    α*(a α)^i ≤ (a α)^j := by
  have h := (a_pos ha).le
  exact (mul_le_of_le_one_left (pow_nonneg h _) ha.2).trans
    (pow_le_pow_of_le_one h (a_le_one ha) le)

theorem alpha_one (i : ℕ) : α*(a α)^i ≤ 1 := by
  simpa only [pow_zero] using alpha_power ha (Nat.zero_le i)

theorem theta_bound : 100000 ≤ (Θ α:ℝ)*(α*(a α)^7) :=
  (div_le_iff₀ (mul_pos ha.1 (pow_pos (a_pos ha) _))).mp (Nat.le_ceil _)

theorem theta_two : 2 ≤ (Θ α:ℝ) := by
  have h := mul_le_of_le_one_right (Nat.cast_nonneg (Θ α)) (alpha_one ha 7)
  linarith only [theta_bound ha,h]

theorem theta_one : 1 ≤ (Θ α:ℝ) := (by norm_num : (1:ℝ) ≤ 2).trans (theta_two ha)

theorem theta_pos : 0 < Θ α := by
  exact_mod_cast (lt_of_lt_of_le zero_lt_one (theta_one ha))

theorem large : 100000*(Θ α:ℝ) ≤ (M α:ℝ)*α*(a α)^2 := by
  rw [mul_assoc]
  exact (div_le_iff₀ (mul_pos ha.1 (sq_pos_of_pos (a_pos ha)))).mp (Nat.le_ceil _)

theorem m_pos : 0 < M α := by
  refine Nat.pos_of_ne_zero fun h => ?_
  have up := large ha
  rw [h,Nat.cast_zero,zero_mul,zero_mul] at up
  linarith only [up,theta_one ha]

theorem cap : 1000*(M α:ℝ)^3 ≤ (N α:ℝ)*α :=
  (div_le_iff₀ ha.1).mp (Nat.le_ceil _)

theorem n_pos : 0 < N α := by
  refine Nat.pos_of_ne_zero fun h => ?_
  have up := cap ha
  rw [h,Nat.cast_zero,zero_mul] at up
  exact (mul_pos (by norm_num : (0:ℝ) < 1000) (pow_pos (Nat.cast_pos.mpr (m_pos ha)) 3)).not_ge up

theorem big : 2 < 4*α/5*(Θ α:ℝ)*(a α)^2 := by
  have lo := mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (a_pos ha).le (a_le_one ha) (by decide : 2 ≤ 7))
    (mul_nonneg (Nat.cast_nonneg (Θ α)) ha.1.le)
  linarith only [lo,theta_bound ha]

theorem eps_pos (n : ℕ) : 0 < eps α n :=
  div_pos (mul_pos ha.1 (pow_pos (a_pos ha) _)) (by positivity)

theorem eps_cost (n i : ℕ) (hi : i ≤ 12) :
    10^12*(n:ℝ)^i * eps α n ≤ α*(a α)^10 := by
  have den : 0 < (10:ℝ)^12*((n:ℝ)+1)^12 := by positivity
  have h : (n:ℝ)^i ≤ ((n:ℝ)+1)^12 :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_add_of_nonneg_right zero_le_one) i).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg n)) hi)
  refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 10^12)) (eps_pos ha n).le).trans_eq ?_
  exact mul_div_cancel₀ _ den.ne'

theorem eps_cost0 (n : ℕ) : 10^12*eps α n ≤ α*(a α)^10 := by
  simpa only [pow_zero,mul_one] using eps_cost ha n 0 (by decide)

theorem eps_cost1 (n : ℕ) : 10^12*(n:ℝ)*eps α n ≤ α*(a α)^10 := by
  simpa only [pow_one] using eps_cost ha n 1 (by decide)

theorem eps_le_one (n : ℕ) : eps α n ≤ 1 := by
  linarith only [eps_cost0 ha n,alpha_one ha 10]

theorem b_nn (n : ℕ) : 0 ≤ b α n := by
  have p := a_pos ha
  have e := eps_pos ha n
  unfold b
  positivity

theorem b_tiny (n : ℕ) : b α n ≤ a α := by
  apply le_of_mul_le_mul_right _ (a_pos ha)
  rw [b, add_mul, div_mul_cancel₀ _ (a_pos ha).ne']
  have h := mul_le_of_le_one_right (eps_pos ha n).le (a_le_one ha)
  linarith only [h, eps_cost0 ha n, eps_cost1 ha n, alpha_power ha (by decide : 2 ≤ 10),
    sq_nonneg (a α)]

theorem b_small (n : ℕ) : 100*(n:ℝ)*b α n ≤ 1 := by
  apply le_of_mul_le_mul_right _ (a_pos ha)
  rw [mul_assoc, b, add_mul, div_mul_cancel₀ _ (a_pos ha).ne', one_mul]
  have h := mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg n) (eps_pos ha n).le)
    (a_le_one ha)
  have p := alpha_power ha (by decide : 1 ≤ 10)
  rw [pow_one] at p
  linarith only [h, p, a_pos ha, eps_cost1 ha n, eps_cost ha n 2 (by decide)]

theorem variance (n : ℕ) : 100*(n:ℝ)^2*(5*eps α n) ≤ 1 := by
  linarith only [eps_cost ha n 2 (by decide),alpha_one ha 10]

omit ha in
theorem steps_pos (_ha : α ∈ Set.Ioc (0:ℝ) 1) (n : ℕ) : 0 < steps α n := Nat.add_pos_left Nat.one_pos _

theorem steps_bound (n : ℕ) : 4*(n:ℝ) ≤ (steps α n:ℝ) * (eps α n)^2 := by
  rw [← div_le_iff₀ (sq_pos_of_pos (eps_pos ha n))]
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_add_left _ 1))

theorem changes_pos (n : ℕ) : 0 < changes α n :=
  Nat.ceil_pos.mpr (div_pos (by norm_num) (eps_pos ha n))

theorem changes_bound (n : ℕ) : 4/(changes α n:ℝ) ≤ eps α n := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr (changes_pos ha n)),mul_comm,← div_le_iff₀ (eps_pos ha n)]
  exact Nat.le_ceil _

#print axioms big
#print axioms b_small
#print axioms steps_bound
#print axioms changes_bound
end ConcreteF.Row.Sc
