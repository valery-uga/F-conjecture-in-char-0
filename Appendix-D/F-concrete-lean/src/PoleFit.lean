import PoleNamed
import PolePrice

/-!
# The entire path calculation fits before the child plane

The board depth already pays for the affine precision and for all
the new probes in the parent. No enlargement of the child is required
once it contains this board depth.
-/
open scoped Classical
open ConcreteF.Final ConcreteF.Windows
open ExplicitCurve (P E)
noncomputable section
namespace ConcreteF.ManyPole.Ray
set_option maxHeartbeats 950000
set_option maxRecDepth 4400
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

theorem fit {n B D c : ℕ} (big : primeP ≤ n) (cap : n ≤ jump 10003 c)
    (later : late c ≤ B) (child : B ≤ D) (high : B ≤ actionDepth) :
    Fit n B D (samples c) (input c) (P (input c)) := by
  obtain ⟨hu,lo,unit,num,room⟩ := sizes big cap
  have h : 100 ≤ input c := (Regular.p100 big).trans ((Nat.le_add_right _ 7).trans lo)
  have paid := (payable c).trans later
  have pk : P (input c) ≤ B :=
    (P.grows _).trans ((E.grows _).trans paid)
  have square := WordEst.extra h
  have thick : 100*input c ≤ 10*input c*input c :=
    Nat.mul_le_mul_right _ (by omega)
  have enough := thick.trans square
  refine ⟨hu,unit.trans (P.grows _),by omega,by omega,num,room,lo,by omega,?_,
    by omega,paid,child,high⟩
  unfold originDepth
  have prod := Nat.mul_le_mul_right (input c+14) (Nat.succ_le_succ num)
  refine le_trans ?_ (square.trans pk)
  nlinarith only [lo,prod,thick,h]

#print axioms fit
end ConcreteF.ManyPole.Ray
