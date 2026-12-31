import ObserveCut

/-! Explicit sample sizes for P. The outer precision is a = 1/t. -/
open scoped Classical
open ConcreteF.Final ConcreteF.CRT
open ExplicitCurve (E P)
noncomputable section
namespace ConcreteF.Windows.Observe.Counts
set_option maxHeartbeats 900000
set_option maxRecDepth 4600
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
open ConcreteF.Row (stepDepth)
open ConcreteF.Motions
open ExplicitCurve (repeatFn repeat_size_grows)
variable {x i t : ℕ}

def cutoffDepth (x : ℕ) := jump 23 x
def duration (t : ℕ) := 100*sample t

theorem duration_pos (big : primeP ≤ t) : 0 < duration t :=
  Nat.mul_pos (by decide) (order big).2.1

theorem reserve_cut (big : primeP ≤ t) (le : E t ≤ x) :
    duration t * stepDepth (cutoffDepth x) ≤ jump 24 x := by
  have lo := big.trans ((E.grows _).trans (le.trans ((jump 23).grows _)))
  have hi := Regular.p100 lo
  have u := Within.start (primeP_prime.two_le.trans lo) (le_refl _)
  have s := u.weaken ((paid big).2.2.1.trans (le.trans ((jump 23).grows _)))
  have d := (u.weaken hi).mul s
  have price := (d.mul ((u.add u).add (u.weaken (by omega : 12 ≤ (jump 23) x)))).pay (by omega)
  exact price.trans (Price.budget le_rfl)

theorem front_cap (big : primeP ≤ x) (le : i ≤ x) :
    5*front x i+20 ≤ cutoffDepth x := by
  have hi := Regular.p100 (big.trans (((jump 21).grows _).trans (front_high x i)))
  have small := primeP_prime.two_le.trans
    (big.trans (((jump 21).grows _).trans (front_high x i)))
  have u := Within.start small (le_refl _)
  exact (((u.weaken (by omega : 5 ≤ front x i)).mul u).add
    (u.weaken (by omega : 20 ≤ front x i))).pay (by omega) |>.trans (front_room le le_rfl)

theorem rate_cut (t : ℕ) : (duration t:ℝ)⁻¹ = error t / 100 := by
  unfold duration error
  push_cast
  rw [mul_inv_rev,div_eq_mul_inv]

#print axioms reserve_cut
end ConcreteF.Windows.Observe.Counts
