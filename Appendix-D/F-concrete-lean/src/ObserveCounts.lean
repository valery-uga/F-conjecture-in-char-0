import ObserveParentResult

/-! Explicit sample sizes for P. The outer precision is a = 1/t. -/
open scoped Classical
open ConcreteF.Final ConcreteF.CRT
open ExplicitCurve (E P)
noncomputable section
namespace ConcreteF.Windows.Observe.Counts
set_option maxHeartbeats 900000
set_option maxRecDepth 4600
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

def rows (t : ℕ) := 100*t^7
def digits (t : ℕ) := 100*(rows t)^3
def sample (t : ℕ) := (8*digits t)^2
def directions (t : ℕ) := 12*sample t
def powers (t : ℕ) := 36*(directions t)^3*sample t
def steps (t : ℕ) := 480*(sample t)^2
def error (t : ℕ) := (sample t:ℝ)⁻¹
def deviation (t : ℕ) := (digits t:ℝ)⁻¹
def loss (t : ℕ) := (t:ℝ)⁻¹

variable {t : ℕ}

theorem paid (big : primeP ≤ t) :
    rows t ≤ E t ∧ digits t ≤ E t ∧ sample t ≤ E t ∧ directions t ≤ E t ∧
    powers t ≤ E t ∧ steps t ≤ E t := by
  have hi := Regular.huge big
  have u := Within.start (primeP_prime.two_le.trans big) (le_refl _)
  have c := u.weaken (show 100 ≤ t by omega)
  have a := c.mul (u.pow (u.weaken (by omega : 7 ≤ t)))
  have three := u.weaken (by omega : 3 ≤ t)
  have b := c.mul (a.pow three)
  have two := u.weaken (by omega : 2 ≤ t)
  have s := ((u.weaken (by omega : 8 ≤ t)).mul b).pow two
  have d := (u.weaken (by omega : 12 ≤ t)).mul s
  have p := ((u.weaken (by omega : 36 ≤ t)).mul (d.pow three)).mul s
  have z := (u.weaken (by omega : 480 ≤ t)).mul (s.pow two)
  exact ⟨a.pay (by omega),b.pay (by omega),s.pay (by omega),d.pay (by omega),
    p.pay (by omega),z.pay (by omega)⟩

theorem bounds (big : primeP ≤ t) :
    100 ≤ t ∧ t ≤ rows t ∧ 100*t^2 ≤ digits t ∧ digits t ≤ sample t := by
  have hi := Regular.p100 big
  have a : t ≤ rows t := by
    unfold rows
    exact (Nat.le_self_pow (by decide : 7 ≠ 0) t).trans (Nat.le_mul_of_pos_left _ (by decide))
  have b := (Nat.pow_le_pow_left a 2).trans (Nat.pow_le_pow_right (by omega : 0 < rows t) (by decide : 2 ≤ 3))
  exact ⟨hi,a,Nat.mul_le_mul_left _ b,(Nat.le_mul_of_pos_left _ (by decide : 0 < 8)).trans
    (Nat.le_self_pow (by decide : 2 ≠ 0) _)⟩

theorem order (big : primeP ≤ t) :
    t ≤ digits t ∧ 0 < sample t ∧ 0 < steps t := by
  obtain ⟨hi,_,b,c⟩ := bounds big
  have le := (Nat.le_self_pow (by decide : 2 ≠ 0) t).trans
    ((Nat.le_mul_of_pos_left _ (by decide : 0 < 100)).trans b)
  have l : 0 < sample t := by omega
  exact ⟨le,l,by unfold steps; positivity⟩

#print axioms paid
end ConcreteF.Windows.Observe.Counts
