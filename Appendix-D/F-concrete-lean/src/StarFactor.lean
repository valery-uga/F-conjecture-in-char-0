import PoleConstant
import PoleCombine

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
variable {k : Type*} [Field k]

def scalarUnit (s : kˣ) : (RatFunc k)ˣ := Units.mk0 (C s.val) ((map_ne_zero C).mpr s.ne_zero)

def turn (a r : Groundˣ) (p q : Ground) :=
  motion a 0 (scalarUnit (r*a)) (lin p q)

theorem turn_apply (a r : Groundˣ) (p q : Ground) (F : RatFunc Ground) :
    turn a r p q F = lin p q+C (r.val*a.val)*sub a 0 F := rfl

theorem star_factor (a r : Groundˣ) (p q c : Ground) :
    timesX⁻¹ * motion a 0 (scalarUnit r) (poly p q c) * timesX =
      Row.motion pole c * turn a r p q := by
  rw [mul_assoc,inv_mul_eq_iff_eq_mul]
  ext1 F
  simp only [Equiv.Perm.mul_apply,timesX_apply,turn_apply,motion_apply,scalarUnit,Units.val_mk0,
    Row.motion,translation_apply,poly,lin,PoleWork.pole,map_mul,sub_var,map_zero,add_zero]
  have h : (X:RatFunc Ground) ≠ 0 := RatFunc.X_ne_zero
  field_simp
  ring

theorem turn_scales (a r : Groundˣ) (p q s : Ground) :
    turn a r p q * Row.motion pole s = Row.motion pole (r.val*s) * turn a r p q := by
  ext1 F
  simp only [Equiv.Perm.mul_apply,turn_apply,Row.motion,translation_apply,PoleWork.pole,map_mul,map_add,
    map_div₀,map_one,sub_const,sub_var,map_zero,add_zero]
  have h : (X:RatFunc Ground) ≠ 0 := RatFunc.X_ne_zero
  have n := (map_ne_zero C).mpr a.ne_zero
  field_simp
  ring

#print axioms star_factor
#print axioms turn_scales
end ConcreteF.Windows.Observe
