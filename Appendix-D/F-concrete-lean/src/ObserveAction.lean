import ObserveOrbit

/-! Stabilizers at a named anchor in arbitrary chart coordinates. -/
open scoped Classical
open RatFunc (C X)
open RationalSections.LabelHeight (sub sub_const sub_var)
open ConcreteF.Final ConcreteF.Motions
open Multiplicative
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 800000
variable {k : Type*} [Field k]

abbrev AdditiveLabels (k : Type*) [Field k] := Multiplicative (RatFunc k)

def act (g : Posn k) : AdditiveLabels k →* Posn k where
  toFun u := g * translation u.toAdd * g⁻¹
  map_one' := by
    have t : translation (0:RatFunc k) = 1 := by ext1 x; simp
    change g * translation 0 * g⁻¹ = 1
    rw [t,mul_one,mul_inv_cancel]
  map_mul' u v := by
    change g * translation (u.toAdd + v.toAdd) * g⁻¹ = _
    rw [translation_add]
    group

def fixAt (x : RatFunc k) (s : kˣ) (t : k) (r : kˣ) : Posn k :=
  motion s t (Units.mk0 (C r.val) ((map_ne_zero _).mpr r.ne_zero))
    (x-C r.val * sub s t x)

theorem fix_formula (x : RatFunc k) (s : kˣ) (t : k) (r : kˣ) (y : RatFunc k) :
    fixAt x s t r y = x+C r.val*(sub s t y - sub s t x) := by
  rw [fixAt,motion_apply,Units.val_mk0]
  ring

theorem fixes (g : Posn k) (x : RatFunc k) (s : kˣ) (t : k) (r : kˣ) :
    (g*fixAt x s t r*g⁻¹) (g x) = g x := by
  simp only [Equiv.Perm.mul_apply]
  rw [show g⁻¹ (g x) = x from g.symm_apply_apply _,fix_formula]
  ring_nf

theorem conjugation (g : Posn k) (x : RatFunc k) (s : kˣ) (t : k) (r : kˣ)
    (h : RatFunc k) :
    (g*fixAt x s t r*g⁻¹)*act g (ofAdd h) =
      act g (ofAdd (C r.val * sub s t h))*(g*fixAt x s t r*g⁻¹) := by
  have eq : fixAt x s t r * translation h =
      translation (C r.val * sub s t h) * fixAt x s t r := by
    ext1 y
    simp only [Equiv.Perm.mul_apply,fix_formula,translation_apply,map_add]
    ring
  change _ * (g*translation h*g⁻¹) = (g*translation (C r.val * sub s t h)*g⁻¹)*_
  simp only [mul_assoc,inv_mul_cancel_left]
  rw [←mul_assoc (fixAt _ _ _ _),eq,mul_assoc]

#print axioms conjugation
end ConcreteF.Windows.Observe
