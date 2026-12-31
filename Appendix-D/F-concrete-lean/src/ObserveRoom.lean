import ObserveInequalities

/-! Explicit sample sizes for P. The outer precision is a = 1/t. -/
open scoped Classical
open ConcreteF.Final ConcreteF.CRT
open ExplicitCurve (E P)
noncomputable section
namespace ConcreteF.Windows.Observe.Counts
set_option maxHeartbeats 900000
set_option maxRecDepth 4600
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
open Fluct.MatrixDepth
variable {x m n : ℕ}

theorem quad_paid (big : primeP ≤ x) (hm : m ≤ x) (hn : n ≤ x) :
    quadSize x (Fin m) (Fin n) + 7 ≤ E x := by
  have u := Within.start (primeP_prime.two_le.trans big) (le_refl _)
  have hi := Regular.p100 big
  have a := u.weaken hm
  have b := u.weaken hn
  have c := a.mul (a.mul (a.mul (a.mul (b.mul (b.mul b)))))
  have l := (u.add (u.weaken (by omega : 10 ≤ x))).add c
  simp only [quadSize,Fluct.Request,RationalSections.FourShifts.Triple,Fintype.card_prod,Fintype.card_fin]
  exact (((l.add (u.weaken (by omega : 1 ≤ x))).add a).add (u.weaken (by omega : 7 ≤ x))).pay (by omega)

theorem plus_ten (big : primeP ≤ x) : x+10 ≤ E x := by
  have hi := Regular.p100 big
  have u := Within.start (primeP_prime.two_le.trans big) (le_refl _)
  exact (u.add (u.weaken (by omega : 10 ≤ x))).pay (by omega)

theorem line_paid (big : primeP ≤ x) : lineDepth x ≤ E (E (E x)) :=
  (Nat.add_le_add le_rfl (by decide : 2 ≤ 10)).trans
    (plus_ten (big.trans ((E.grows _).trans (E.grows _))))

theorem matrix_paid (big : primeP ≤ x) (hm : m ≤ x) (hn : n ≤ x) :
    matrixDepth x m n ≤ E (E (E (E (E (E (E x)))))) := by
  have le := (E.grows x).trans (line_grows x)
  have a : gridDepth x m n ≤ E (lineDepth x) :=
    (Nat.add_le_add le_rfl (by decide : 6 ≤ 7)).trans
      (quad_paid (big.trans le) (hm.trans le) (hn.trans le))
  have high := big.trans (((E.grows _).trans (grid_high x m n)).trans (tiny_grows x m n))
  exact (plus_ten high).trans (E.mono (E.mono (E.mono (a.trans (E.mono (line_paid big))))))

theorem memory (big : primeP ≤ x) (hm : m ≤ x) (hn : n ≤ x) :
    Experiment.size (matrixDepth x m n) m n ≤ E (matrixDepth x m n) := by
  have h := ((E.grows _).trans (grid_high x m n)).trans ((tiny_grows x m n).trans
    (Nat.le_add_right _ 10))
  exact quad_paid (big.trans h) (hm.trans h) (hn.trans h)

#print axioms matrix_paid
end ConcreteF.Windows.Observe.Counts
