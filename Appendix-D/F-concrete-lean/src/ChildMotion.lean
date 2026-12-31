import Table

/-! # Base dilation in the child chart -/
open scoped Classical
open ConcreteF.Motions
open RationalSections.LabelHeight (sub sub_comp sub_const sub_var)
noncomputable section
namespace ConcreteF.Child

variable {k : Type*} [Field k] {w c : k} {r : kˣ} {d : ℕ}

def base (c : k) (r : kˣ) : Posn k :=
  motion r⁻¹ ((1-(r⁻¹).val)*c) 1 0

theorem base_apply (c : k) (r : kˣ) (R : RatFunc k) :
    base c r R = sub r⁻¹ ((1-(r⁻¹).val)*c) R := by
  rw [base,motion_apply,Units.val_one,one_mul,zero_add]

theorem base_X (c : k) (r : kˣ) :
    base c r RatFunc.X = RatFunc.C c + RatFunc.C ((r:k)⁻¹)*(RatFunc.X - RatFunc.C c) := by
  rw [base_apply,sub_var,Units.val_inv_eq_inv_val,map_mul,map_sub,map_one]
  ring

theorem base_C (c : k) (r : kˣ) (a : k) : base c r (RatFunc.C a) = RatFunc.C a := by
  rw [base_apply,sub_const]

theorem base_one (c : k) : base c 1 = 1 := by
  ext1 x
  simp [base_apply]

theorem base_mul (c : k) (r s : kˣ) :
    base c (r*s) = base c r * base c s := by
  ext1 x
  rw [Equiv.Perm.mul_apply,base_apply,base_apply,base_apply,sub_comp,mul_inv_rev,Units.val_mul]
  congr 2
  ring

theorem base_inv (c : k) (r : kˣ) : base c r⁻¹ = (base c r)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← base_mul,inv_mul_cancel,base_one]

theorem base_small (hc : RatFunc.C c ∈ opSet w d) (hr : RatFunc.C r.val ∈ opSet w d) :
    small w (d+3) (base c r) := by
  have ri : RatFunc.C (r⁻¹).val ∈ opSet w (d+1) := by
    rw [Units.val_inv_eq_inv_val,map_inv₀]
    exact opSet_inv hr
  unfold base
  apply small_motion
  · exact opSet_mono _ (by omega) ri
  · rw [map_mul,map_sub,map_one]
    exact opSet_mul (opSet_sub (opSet_one _ _) ri) (opSet_mono _ (by omega) hc)
  · rw [Units.val_one]; exact opSet_one _ _
  exact opSet_zero _ _

#print axioms base_X
#print axioms base_mul
#print axioms base_small
end ConcreteF.Child
