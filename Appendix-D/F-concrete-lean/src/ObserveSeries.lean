import ObserveSupply

/-! A bounded witness for the full quadratic group supplies both its
quadratic chart and the linear restriction used in the starred case. -/
open scoped Classical
open ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy
open ConcreteF.TriEnergy.Residual.FixedField (sites sites_mono)
open RationalSections.Localization (AllPlaces placeNorm)
open ExplicitCurve (E)
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 950000
set_option maxRecDepth 4600
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
open Counts

variable {T : Table Ground} {J : Type} [Fintype J] {t x j0 : ℕ}
    {g : J → Posn Ground} {star : Bool} {v : J → AllPlaces Ground}

structure System (T : Table Ground) (t x j0 : ℕ) (g : J → Posn Ground)
    (star : Bool) (v : J → AllPlaces Ground) where
  f : J → T.Point → ℝ
  d : J → ℝ
  nn : ∀ j, 0 ≤ d j
  size : ∑ j, sqNorm T (f j) ≤ 1
  cost : ∑ j, d j ^ 2 ≤ (error t/100)^2
  supply : ∀ j, Supply T x j0 (g j) star (v j) (f j) (d j)
  frame : ∀ j, small omegaK x (g j)
  place : ∀ j, v j ∈ sites x

namespace System
variable (a : System T t x j0 g star v)

def series (linear : Bool) (u : J → Fin 3 → RatFunc Ground) (j : J) :=
  chart t (a.supply j) linear (u j)
def drift (j : J) := a.d j + error t / 100 * rootNorm T (a.f j)

theorem nonneg (j : J) : 0 ≤ a.drift j :=
  add_nonneg (a.nn j) (mul_nonneg (by unfold error; positivity) (rootNorm_nn _ _))

theorem budget : ∑ j, a.drift j ^ 2 ≤ 4*(error t/100)^2 := by
  have eq (j) : a.drift j ^ 2 ≤ 2*a.d j ^ 2 + 2*(error t/100)^2*sqNorm T (a.f j) := by
    unfold drift
    rw [←rootNorm_sq]
    linarith only [sq_nonneg (a.d j - error t / 100 * rootNorm T (a.f j))]
  refine (Finset.sum_le_sum fun j _ => eq j).trans ?_
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
  linarith only [a.cost,mul_le_mul_of_nonneg_left a.size (sq_nonneg (error t/100))]

variable (linear : Bool) (u : J → Fin 3 → RatFunc Ground)

theorem norm : ∑ j, sqNorm T ((a.series linear u j).f) ≤ 1 :=
  (Finset.sum_le_sum fun j _ => trim_norm (a.supply j).finite (a.supply j).pos).trans a.size

theorem unit (j : J) (w : T.Point) : (a.series linear u j).f w ∈ Set.Icc (0:ℝ) 1 :=
  trim_unit (a.supply j).pos w

theorem support (big : primeP ≤ t) (le : E t ≤ x) (room : jump 24 (jump j0 x) ≤ actionDepth) :
    supported (a.series linear u) (T.expand omegaK actionDepth) :=
  fun _ _ h => trim_support ((reserve_cut big (le.trans ((jump j0).grows x))).trans room) _ h

theorem ready (big : primeP ≤ t) (le : E t ≤ x) (anc : ∀ j k, Anchor linear x (u j k)) (j : J) :
    (a.series linear u j).allowed (schedule j0 big le) (a.drift j) :=
  (a.supply j).allowed big le (a.frame j) (a.place j) (anc j)

#print axioms budget
end System
end ConcreteF.Windows.Observe
