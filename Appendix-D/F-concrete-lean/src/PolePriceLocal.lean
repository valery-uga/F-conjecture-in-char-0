import PoleIndex

/-! A finite list of candidate pole charts, independent of the final drift. -/
open scoped Classical
open RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.Physical ConcreteF.Motions
open ConcreteF.LinearChild (loss pos top)
open ExplicitCurve (P E)
open RatFunc (C X)
noncomputable section
namespace ConcreteF.Windows.PoleWork
set_option maxHeartbeats 1050000
set_option maxRecDepth 4600
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {T : Table Ground} {p x : ℕ}

def depth (x : ℕ) := jump 124 x
def clock (x : ℕ) := jump 130 x
def firstDepth (x : ℕ) := jump 301 (clock x+2)
def fullDepth (x : ℕ) := jump 7 (jump 550 (clock x+2))

theorem prices (big : primeP ≤ x) :
    depth x+3 ≤ clock x ∧ Fintype.card (Index (depth x)) ≤ clock x ∧
    clock x+2 ≤ firstDepth x ∧ firstDepth x ≤ fullDepth x ∧
    fullDepth x ≤ jump 560 x ∧ jump 560 (clock x) ≤ jump 561 x := by
  have high := (Regular.p100 big).trans ((jump 130).grows _)
  have start : clock x+2 ≤ jump 131 x := (Nat.add_le_add le_rfl (by decide : 2 ≤ 9)).trans
    (RayStage.prep (Regular.p100 big) (by decide))
  have c : jump 550 (clock x+2) ≤ jump 551 x :=
    ((jump 550).mono start).trans (jump_comp (by decide) (by decide))
  exact ⟨(Nat.add_le_add le_rfl (by decide : 3 ≤ 9)).trans
    (RayStage.prep (Regular.p100 big) (by decide)),
    (count_index (big.trans ((jump 124).grows _))).trans (jump_comp (by decide) (by decide)),
    (jump 301).grows _,(jump_order (by decide : 301 ≤ 550) _).trans ((jump 7).grows _),
    ((jump 7).mono c).trans (jump_comp (by decide) (by decide)),jump_comp (by decide) (by decide)⟩

theorem sum_budget (big : primeP ≤ x) :
    (Fintype.card (Index (depth x)):ℝ)*(11*loss (firstDepth x)) ≤ loss x := by
  have h : x ≤ clock x := (jump 130).grows x
  have hi := (Regular.p100 big).trans h
  have hp := primeP_prime.pos.trans_le big
  have fp : 0 < firstDepth x := hp.trans_le (h.trans ((Nat.le_add_right _ 2).trans ((jump 301).grows _)))
  have sz := (prices big).2.1
  have w : Fintype.card (Index (depth x))*11*x ≤ firstDepth x := by
    refine (Nat.mul_le_mul (Nat.mul_le_mul sz (by omega : 11 ≤ clock x)) h).trans ?_
    rw [←sq,←pow_succ]
    exact (Row.Sc.pow_le_P hi (by decide)).trans
      ((P_le_jump 301 _).trans ((jump 301).mono (Nat.le_add_right _ 2)))
  rw [loss,loss,←mul_assoc,←div_eq_mul_inv,←one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast w

#print axioms prices
end ConcreteF.Windows.PoleWork
