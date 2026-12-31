import ObserveRates

/-! Explicit sample sizes for P. The outer precision is a = 1/t. -/
open scoped Classical
open ConcreteF.Final ConcreteF.CRT
open ExplicitCurve (E P)
noncomputable section
namespace ConcreteF.Windows.Observe.Counts
set_option maxHeartbeats 900000
set_option maxRecDepth 4600
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
open ExplicitCurve (repeatFn repeat_size_grows count count_ge)
variable {x N t i : ℕ}

def base (x N i : ℕ) := repeatFn (jump 20).eval (N-i) x
def front (x i : ℕ) := repeatFn (jump 20).eval i (jump 21 x)

theorem reserve (big : primeP ≤ x) :
    nextWidth (jump 10 x) ≤ jump 20 x := by
  have h := big.trans (((jump 10).grows _).trans ((E.grows _).trans (E.grows _)))
  have a := (Nat.add_le_add le_rfl (by decide : 3 ≤ 10)).trans (plus_ten h)
  have l := Price.budget (Price.budget (Price.budget (le_refl (jump 10 x))))
  exact (E.mono (a.trans l)).trans ((Price.budget (le_refl (jump 13 x))).trans
    (jump_order (by decide) _))

theorem front_high (x i : ℕ) : jump 21 x ≤ front x i :=
  repeat_size_grows (jump 20) _ _

theorem base_low (x N i : ℕ) : x ≤ base x N i := repeat_size_grows (jump 20) _ _

def plan (j : ℕ) (big : primeP ≤ x) (budget : N ≤ x) : Schedule N where
  B := base x N
  D := front (jump j x)
  big i := big.trans (base_low _ _ _)
  base i := (jump_budget 20 x ((Nat.sub_le N i).trans (budget.trans
    ((Nat.le_succ _).trans (count_ge _))))).trans (((jump 21).mono ((jump j).grows x)).trans (front_high _ _))
  request i := jump 10 (base x N (i+1))
  room _ _ := (jump 10).grows _
  narrow i hi := by
    have eq : base x N i = jump 20 (base x N (i+1)) := by
      unfold base
      rw [show N-i = N-(i+1)+1 by omega,repeatFn]
    rw [eq]
    exact reserve (big.trans (base_low _ _ _))
  later i _ := E_le_jump 20 (front (jump j x) i)

theorem front_room (budget : N ≤ x) (hi : i ≤ N) :
    E (front x i) ≤ jump 23 x := by
  have b : i ≤ count (jump 21 x) := hi.trans (budget.trans (((jump 21).grows x).trans
    ((Nat.le_succ _).trans (count_ge _))))
  have top := (jump_budget 20 (jump 21 x) b).trans
    (jump_comp (by decide : 21 < 22) (by decide : 21 < 22))
  exact Price.budget top

theorem matrix_room {m n : ℕ} (big : primeP ≤ x) (hm : m ≤ x) (hn : n ≤ x) :
    matrixDepth x m n ≤ jump 10 x := by
  have b := Price.budget (Price.budget (Price.budget (E_le_jump 0 x)))
  have c := Price.budget (Price.budget (Price.budget b))
  exact (matrix_paid big hm hn).trans (c.trans (jump_order (by decide) _))

theorem timed (j : ℕ) (big : primeP ≤ t) (le : E t ≤ x) (room : jump 23 (jump j x) ≤ actionDepth)
    (hi : i < steps t) :
    let p := plan j (big.trans ((E.grows _).trans le)) ((paid big).2.2.2.2.2.trans le)
    Rates p i (error t) (loss t) (deviation t) (directions t) (powers t)
      (sample t) (rows t) (digits t) := by
  intro p
  have low := le.trans (base_low x (steps t) (i+1))
  exact rates big hi low (matrix_room (p.big _) ((paid big).1.trans low)
    ((paid big).2.2.1.trans low)) ((front_room ((paid big).2.2.2.2.2.trans (le.trans ((jump j).grows x))) hi).trans room)

#print axioms timed
end ConcreteF.Windows.Observe.Counts
