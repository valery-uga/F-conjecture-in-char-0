import ObserveClean

/-! The two horizontal experiments on their normalized charts. -/
open scoped Classical
open RatFunc (C X)
open RationalSections.LabelHeight (sub sub_const sub_var)
open ConcreteF.Final ConcreteF.TriEnergy
noncomputable section
namespace ConcreteF.Windows.Observe.Horizontal
set_option maxHeartbeats 850000
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

def endpoint (star : Bool) : RatFunc Ground := if star then X^2 else 1
def test (star : Bool) (s : Ground) :=
  if star then Fluct.nearT X s else Fluct.hor X s
def left (star : Bool) (s : Ground) :=
  if star then Fluct.starO X s else Fluct.left X s
def right (star : Bool) (s : Ground) :=
  if star then Fluct.starX X s else Fluct.right X s

theorem triangle (star : Bool) : transverse (endpoint star-X) (0-X) := by
  refine ⟨sub_ne_zero.mpr RatFunc.X_ne_zero.symm,?_⟩
  intro c eq
  have shifted := congrArg (sub 1 (1:Ground)) eq
  cases star
  · simp only [endpoint,Bool.false_eq_true,if_false,map_sub,map_zero,map_one,map_mul,
      sub_const,sub_var,Units.val_one,one_mul] at eq shifted
    have h : C c = 1 := by linear_combination shifted - eq
    rw [h,one_mul] at eq
    exact one_ne_zero (sub_left_inj.mp eq)
  · simp only [endpoint,if_true,map_sub,map_zero,map_one,map_mul,map_pow,sub_const,
      sub_var,Units.val_one,one_mul] at eq shifted
    have h : (X:RatFunc Ground) - 1 = - C c := by
      apply mul_right_cancel₀ (RatFunc.X_ne_zero)
      linear_combination eq
    have g := congrArg (sub 1 (1:Ground)) h
    simp only [map_sub,map_one,map_neg,sub_const,sub_var,Units.val_one,one_mul] at g
    exact one_ne_zero (show (1:RatFunc Ground) = 0 by linear_combination g - h)

theorem hit (star : Bool) {s : Ground} {S : Finset (RatFunc Ground)} {χ : RatFunc Ground → Fin 4}
    (law : QuartetsOn S χ) (ne : s ≠ 0) (a : 1+s ≠ 0) (b : 1-s ≠ 0)
    (h0 : 0 ∈ S) (h1 : endpoint star ∈ S) (hx : X ∈ S)
    (hl : left star s ∈ S) (hr : right star s ∈ S) (ht : test star s ∈ S)
    (x : χ X = 1) (y : χ 0 = 2) (z : χ (endpoint star) = 3)
    (ok : χ (left star s) = 2 ∨ χ (right star s) = 3) : χ (test star s) ≠ 0 := by
  cases star
  · exact Fluct.horizontal_active law a b h0 h1 hx hl hr ht x y z ok
  exact Fluct.starred_active law ne h0 hx h1 hl hr ht x y z ok

#print axioms triangle
end ConcreteF.Windows.Observe.Horizontal
