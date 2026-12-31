import StarFactor
import PoleReflection

/-! Pull a starred motion through the coordinate X R. -/
open scoped Classical
open ConcreteF.Final ConcreteF.Motions ConcreteF.SecondChart ConcreteF.TriEnergy
open RationalSections.LabelHeight (sub sub_const sub_var sub_comp lin)
open RatFunc (C X)
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 900000
set_option maxRecDepth 4500
open PoleWork (pole)
open Horizontal (flip_apply)
open PoleWork (reflected)

def reflectTurn (a r : Groundˣ) (p q : Ground) :=
  motion a (1-a.val) (scalarUnit (r*a)) (lin p (1-r.val*a.val-p-q))

theorem reflect_turn (a r : Groundˣ) (p q : Ground) :
    Horizontal.flip*turn a r p q = reflectTurn a r p q*Horizontal.flip := by
  ext1 F
  simp only [Equiv.Perm.mul_apply,flip_apply,turn_apply,reflectTurn,motion_apply,
    scalarUnit,Units.val_mk0,lin,map_sub,map_mul,map_one,map_add,sub_const,sub_var,
    sub_comp,Units.val_mul,Units.val_neg,map_neg,Units.val_one]
  rw [show a*(-1) = (-1:Groundˣ)*a from mul_comm _ _,
    show a.val*1+0 = -(1:Ground)*(1-a.val)+1 by ring]
  ring

theorem reflection_factor (a r : Groundˣ) (p q c : Ground) :
    (Horizontal.flip*timesX⁻¹)*motion a 0 (scalarUnit r) (poly p q c)*
      (Horizontal.flip*timesX⁻¹)⁻¹ = Row.motion reflected c * reflectTurn a r p q := by
  have t := star_factor a r p q c
  rw [mul_inv_rev,inv_inv]
  simp only [mul_assoc]
  rw [←mul_assoc (motion _ _ _ _) timesX,← mul_assoc timesX⁻¹,←mul_assoc timesX⁻¹,
    t]
  simp only [←mul_assoc,PoleWork.flip_motion]
  rw [mul_assoc (Row.motion _ _) Horizontal.flip,reflect_turn,mul_assoc,mul_inv_cancel_right]

theorem reflection_scales (a r : Groundˣ) (p q s : Ground) :
    reflectTurn a r p q * Row.motion reflected s =
      Row.motion reflected (r.val*s) * reflectTurn a r p q := by
  apply mul_right_cancel (b:=Horizontal.flip)
  rw [mul_assoc,←PoleWork.flip_motion,←mul_assoc,←reflect_turn,mul_assoc,turn_scales,
    ←mul_assoc,PoleWork.flip_motion,mul_assoc,reflect_turn,←mul_assoc]

#print axioms reflection_scales
end ConcreteF.Windows.Observe
