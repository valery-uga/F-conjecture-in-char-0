import CRTLatticeSchedule

/-!
# The cost of a bounded-depth tree

Each increase of height is allotted ten applications of the bottom
transformer. Even a whole block of calls at the previous level fits
in this allowance. The full number of levels required by the energy
stopping argument costs at most one application of H₁.
-/
open scoped Classical
open ExplicitCurve
open ConcreteF.CRT ConcreteF.CRT.Lattice
open ConcreteF.TriEnergy.Tree
noncomputable section
namespace ConcreteF.TriEnergy.Residual.FixedField
set_option exponentiation.threshold 2048
set_option maxRecDepth 4500
set_option maxHeartbeats 1200000
attribute [local irreducible] ConcreteF.dimD ConcreteF.primeP

def treeCost (K : Size) (h : ℕ) := repeatFn bottom.run (10*h) K

variable {x A m h : ℕ} {t : ℝ}

theorem tick_first (K : Size) (x : ℕ) : K (E x) ≤ H 0 K x := by
  have one : 1 ≤ count x := Nat.le_trans (by decide) (two_le_count x)
  exact (E.grows _).trans (tick_mono K x one)

theorem many_below (K : Size) (x m : ℕ) :
    repeatFn (H 0 K).eval m (K (E x)) ≤ tick (H 0 K) x (m+1) := by
  induction m with
  | zero => exact (tick_first K x).trans (sandwich_ge (H 0 K) x)
  | succ m ih =>
    exact ((H 0 K).mono ih).trans (sandwich_ge _ _)

theorem treeCost_two (K : Size) (h : ℕ) :
    H 0 (H 0 (treeCost K h)) ≤ treeCost K (h+1) :=
  repeat_level bottom (srefl K) (show 10*h + 2 ≤ 10*(h+1) by omega)

theorem treeCost_room (K : Size) (h : ℕ) (big : primeP ≤ x) (le : m ≤ x) :
    E (repeatFn (H 0 (treeCost K h)).eval m (treeCost K h (E x))) ≤
      treeCost K (h+1) x := by
  have lo := primeP_prime.two_le.trans big
  have a := Within.start lo le
  have two := Within.start lo lo
  have slots : m+2 ≤ count x := ((a.add two).pay (Nat.le_trans (by decide) lo)).trans
    (Nat.le_succ _)
  exact (tick_step (many_below (treeCost K h) x m)).trans
    ((tick_mono _ _ slots).trans (treeCost_two K h x))

theorem treeCost_center (K : Size) (h : ℕ) (big : primeP ≤ x) :
    treeCost K h (E x) ≤ treeCost K (h+1) x :=
  (E.grows _).trans (treeCost_room K h big (Nat.zero_le _))

theorem treeCost_le (K : Size) (h : ℕ) : K ≤ treeCost K h :=
  repeat_level bottom (srefl K) (Nat.zero_le _)

theorem treeCost_mono (K : Size) {i j : ℕ} (le : i ≤ j) : treeCost K i ≤ treeCost K j :=
  repeat_level bottom (srefl K) (Nat.mul_le_mul_left 10 le)

theorem levels_le (tol : t⁻¹ ≤ A) (pos : 0 < t) : levels t ≤ A^2+1 := by
  refine Nat.succ_le_succ (Nat.cast_le (α := ℝ) |>.mp ?_)
  rw [Nat.cast_pow,← inv_pow]
  exact (Nat.floor_le (by positivity)).trans (pow_le_pow_left₀ (by positivity) tol _)

theorem treeCost_paid (K : Size) (big : primeP ≤ A) (tol : t⁻¹ ≤ A) (pos : 0 < t) :
    treeCost K (levels t) A ≤ H 1 K A := by
  have high := budget100 big
  have lo : 2 ≤ A := by omega
  have value := Within.start lo (Nat.le_refl _)
  have two := Within.start lo lo
  have ten := Within.start lo (by omega : 10 ≤ A)
  have one := Within.start lo (by omega : 1 ≤ A)
  have steps : 10*levels t ≤ count A :=
    ((ten.mul (((value.pow two).add one).weaken (levels_le tol pos))).pay
      (by omega)).trans (Nat.le_succ _)
  exact repeat_level bottom (srefl K) steps A

#print axioms treeCost_room
#print axioms treeCost_paid
end ConcreteF.TriEnergy.Residual.FixedField
