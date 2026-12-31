import ObserveHTransfer

/-! Translate the three normalized experiments back to the original chart. -/
open scoped Classical
open RatFunc (C X)
open RationalSections.LabelHeight (sub sub_const sub_var)
open ConcreteF.Final ConcreteF.Motions ConcreteF.SecondChart
noncomputable section
namespace ConcreteF.Windows.Observe.Horizontal
set_option maxHeartbeats 850000
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {x y z : Pt Ground} (h : Good x y z)

def flip : Posn Ground := motion (-1) 1 (-1) 1

theorem flip_apply (a : RatFunc Ground) :
    flip a = 1 - sub (-1) 1 a := by
  rw [flip,motion_apply]
  simp [sub_eq_add_neg]

def east := gT h * timesX⁻¹

def west := gT h * flip * timesX⁻¹

theorem east_zero : east h 0 = sec y := by
  have t : (timesX : Posn Ground)⁻¹ 0 = 0 := by
    apply timesX.injective
    rw [show timesX ((timesX : Posn Ground)⁻¹ 0) = 0 from timesX.apply_symm_apply _]
    simp
  rw [east,Equiv.Perm.mul_apply,t,gT_zero]

theorem west_zero : west h 0 = sec z := by
  have t : (timesX : Posn Ground)⁻¹ 0 = 0 := by
    apply timesX.injective
    rw [show timesX ((timesX : Posn Ground)⁻¹ 0) = 0 from timesX.apply_symm_apply _]
    simp
  rw [west,Equiv.Perm.mul_apply,t,Equiv.Perm.mul_apply,flip_apply,map_zero,sub_zero,gT_one]

theorem inverse_x (a : RatFunc Ground) : (timesX : Posn Ground)⁻¹ (X*a) = a :=
  timesX.symm_apply_apply a

theorem east_square : east h (X^2) = fourth x y z := by
  rw [east,Equiv.Perm.mul_apply,pow_two,inverse_x,gT_X]

theorem west_square : west h (X^2) = fourth x y z := by
  rw [west,Equiv.Perm.mul_apply,pow_two,inverse_x,Equiv.Perm.mul_apply,flip_apply,sub_var]
  convert gT_X h using 2
  simp

theorem east_shift (u : Ground) :
    east h (X + C u*X) = sec z + C u*(sec z - sec y) := by
  rw [east,Equiv.Perm.mul_apply,show X+C u*X = X*(1+C u) by ring,inverse_x,
    push_constant,gT_one]

theorem west_shift (u : Ground) :
    west h (X + C (-u)*X) = sec y + C u*(sec z - sec y) := by
  rw [west,Equiv.Perm.mul_apply,show X+C (-u)*X = X*(1+C (-u)) by ring,inverse_x,
    Equiv.Perm.mul_apply,flip_apply,map_add,map_one,sub_const,map_neg]
  rw [show (1:RatFunc Ground)-(1+ -C u) = C u by ring,gT_const]

theorem east_x : east h X = sec z := by simpa using east_shift h 0
theorem west_x : west h X = sec y := by simpa using west_shift h 0

#print axioms west_square
#print axioms west_shift
end ConcreteF.Windows.Observe.Horizontal
