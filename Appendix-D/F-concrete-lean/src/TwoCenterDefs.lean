import Table

/-!
# Dilation about a rational section
-/
open ConcreteF.Motions
noncomputable section
namespace ConcreteF.TwoCenter

variable {k : Type*} [Field k]

def dilation (x : RatFunc k) (r : kˣ) : Posn k :=
  motion 1 0 (Units.mk0 (RatFunc.C (r:k)) ((map_ne_zero _).mpr r.ne_zero))
    (x - RatFunc.C (r:k)*x)

theorem dilation_apply (x : RatFunc k) (r : kˣ) (z : RatFunc k) :
    dilation x r z = x + RatFunc.C (r:k) * (z-x) := by
  simp only [dilation,motion_apply,sub_one_zero,Units.val_mk0]
  ring

theorem dilation_small {w : k} {d : ℕ} {x : RatFunc k} {r : kˣ}
    (hx : x ∈ opSet w d) (hr : RatFunc.C (r:k) ∈ opSet w d) :
    small w (d+2) (dilation x r) := by
  apply small_motion
  · rw [Units.val_one,map_one]; exact opSet_one _ _
  · rw [map_zero]; exact opSet_zero _ _
  · exact opSet_mono _ (by omega) hr
  · exact opSet_sub (opSet_mono _ (Nat.le_succ _) hx) (opSet_mul hr hx)

theorem dilation_mul (x : RatFunc k) (r s : kˣ) :
    dilation x (r*s) = dilation x r * dilation x s := by
  ext1 z
  simp only [Equiv.Perm.mul_apply,dilation_apply,Units.val_mul,map_mul]
  ring

theorem dilation_one (x : RatFunc k) : dilation x 1 = 1 := by
  ext1 z
  simp [dilation_apply]

def dilHom (x : RatFunc k) : kˣ →* Posn k where
  toFun := dilation x
  map_mul' := dilation_mul x
  map_one' := dilation_one x

@[simp] theorem dilHom_apply (x : RatFunc k) (r : kˣ) :
    dilHom x r = dilation x r := rfl

end ConcreteF.TwoCenter
