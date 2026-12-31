import StarsScalars

/-!
# Contradiction from the four patterns on the exceptional row
-/
noncomputable section
namespace ConcreteF.Row.Sc

theorem theta_strong {α : ℝ} (ha : α ∈ Set.Ioc (0:ℝ) 1) :
    50000 ≤ ((Θ α:ℝ)-1)*α*(a α)^7 := by
  linarith only [theta_bound ha, alpha_one ha 7]

theorem small_eps {α ε : ℝ} {n : ℕ}
    (ha : α ∈ Set.Ioc (0:ℝ) 1) (bound : ε ≤ 16*eps α n) :
    ε ≤ α*(a α)^3/10 := by
  have h := mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (a_pos ha).le (a_le_one ha) (by decide : 3 ≤ 10)) ha.1.le
  have p := mul_pos ha.1 (pow_pos (a_pos ha) 3)
  linarith only [bound,eps_cost0 ha n,h,p]

theorem moment_cap {α ε : ℝ} {m n : ℕ}
    (ha : α ∈ Set.Ioc (0:ℝ) 1) (mn : m ≤ n)
    (he : 0 ≤ ε) (bound : ε ≤ 16 * eps α n) :
    3*((Θ α:ℝ)-1)+3*(m:ℝ)*ε+(m:ℝ)^5*ε^2 ≤ 7*((Θ α:ℝ)-1) := by
  have mp : 0 ≤ (m:ℝ) := Nat.cast_nonneg _
  have mnr : (m:ℝ) ≤ n := Nat.cast_le.mpr mn
  have first : (m:ℝ)*ε ≤ 1 := by
    apply (mul_le_mul mnr bound he (Nat.cast_nonneg n)).trans
    linarith only [eps_cost1 ha n,alpha_one ha 10]
  have small : ε ≤ 1 := by
    linarith only [small_eps ha bound, alpha_one ha 3]
  have second : (m:ℝ)^5 * ε^2 ≤ 1 := by
    have pow := pow_le_pow_left₀ mp mnr 5
    have sq := (pow_le_of_le_one he small (by decide : 2 ≠ 0)).trans bound
    apply (mul_le_mul pow sq (sq_nonneg ε) (by positivity)).trans
    linarith only [eps_cost ha n 5 (by decide),alpha_one ha 10]
  linarith only [first, second,theta_two ha]

theorem rows_gap {α ε G : ℝ} {m n : ℕ} (ha : α ∈ Set.Ioc (0:ℝ) 1)
    (mn : m ≤ n) (he : 0 ≤ ε) (bound : ε ≤ 16*eps α n) (high : 4*α/5 ≤ G) :
    ¬((a α)^3 * G ≤ ε + 3*((3*((Θ α:ℝ)-1) + 3*(m:ℝ)*ε + (m:ℝ)^5*ε^2) /
      ((a α)^2*((Θ α:ℝ)-1))^2)) := by
  let T := (Θ α:ℝ)-1
  have tp : 0 < T := by unfold T; linarith only [theta_two ha]
  have ap := a_pos ha
  have p : 0 < ((a α)^2*T)^2 := by positivity
  have loss : 3*((3*T+3*(m:ℝ)*ε+(m:ℝ)^5*ε^2) / ((a α)^2*T)^2) ≤
      α*(a α)^3/2 := by
    rw [mul_div_assoc',div_le_iff₀ p]
    have c : 3*T+3*(m:ℝ)*ε+(m:ℝ)^5*ε^2 ≤ 7*T := moment_cap ha mn he bound
    have large : 50000 ≤ T*α*(a α)^7 := theta_strong ha
    have lo := mul_le_mul_of_nonneg_right large tp.le
    linarith only [c,lo,tp,show α*a α^3/2 * ((a α)^2*T)^2 =
      T*α*(a α)^7*T/2 by ring]
  have gain := mul_le_mul_of_nonneg_left high (pow_pos ap 3).le
  have pos := mul_pos ha.1 (pow_pos ap 3)
  change ¬(a α^3*G ≤ ε + 3*((3*T+3*(m:ℝ)*ε+(m:ℝ)^5*ε^2) / ((a α)^2*T)^2))
  intro bad
  linarith only [gain,pos,bad,small_eps ha bound,loss]

#print axioms rows_gap
end ConcreteF.Row.Sc
