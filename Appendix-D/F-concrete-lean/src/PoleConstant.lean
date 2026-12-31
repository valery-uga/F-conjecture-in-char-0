import PoleContext

/-! In the constant-side branch it is the translation in direction X
that is scaled by the inverse base dilation. -/
open scoped Classical
open RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.Motions
open ConcreteF.SecondChart (timesX timesX_apply)
open ConcreteF.Oblique (act)
open RatFunc (C X)
noncomputable section
namespace ConcreteF.Windows.PoleWork
set_option maxHeartbeats 1100000
set_option maxRecDepth 4500
variable {s : Groundˣ} {u : (RatFunc Ground)ˣ} {p : RatFunc Ground} {c : Ground}

theorem transport_const (p : RatFunc Ground) (nc : c ≠ 0) (w : u.val * sub s 0 X = C c)
    (q : Ground) (R : RatFunc Ground) :
    Row.motion X q ((motion s 0 u p * timesX : Posn Ground) R) =
      (motion s 0 u p * timesX : Posn Ground) (R+C q*(X/C (s.val*c))) := by
  have ne := (map_ne_zero C).mpr (mul_ne_zero s.ne_zero nc)
  simp only [Equiv.Perm.mul_apply,timesX_apply,motion_apply,Row.motion,translation_apply,
    map_add (sub _ _),map_mul (sub _ _),map_div₀ (sub _ _),sub_const]
  rw [←mul_assoc u.val,←mul_assoc u.val,w,sub_var,map_zero,add_zero]
  have h : C c*(C q*(C s.val * X / C (s.val*c))) = C q*X := by
    rw [←mul_div_assoc,←mul_div_assoc,div_eq_iff ne,map_mul]
    ring
  rw [mul_add,h]
  ring

theorem scale_const (p : RatFunc Ground) (nc : c ≠ 0) (w : u.val * sub s 0 X = C c) :
    Signed.Scales (Row.motion X) (fun r => (act (motion s 0 u p) 0 r)⁻¹) := by
  refine ⟨Alignment.shift0 _,Row.motion_add _,?_⟩
  intro r q
  let M : Posn Ground := motion s 0 u p * timesX
  let V := X/C (s.val*c)
  have move (q : Ground) (R) : Row.motion X q (M R) = M (R+C q*V) :=
    transport_const p nc w q R
  have turn (R) : (act (motion s 0 u p) 0 r)⁻¹ (M R) = M (Child.base 0 r⁻¹ R) := by
    change (M*Child.base 0 r*M⁻¹)⁻¹ (M R) = _
    have e : (M*Child.base 0 r*M⁻¹)⁻¹ = M*Child.base 0 r⁻¹*M⁻¹ := by
      rw [Child.base_inv]
      group
    rw [e,Equiv.Perm.mul_apply,show M⁻¹ (M R) = R from M.symm_apply_apply _,Equiv.Perm.mul_apply]
  ext1 z
  obtain ⟨R,rfl⟩ := M.surjective z
  change (act (motion s 0 u p) 0 r)⁻¹ (Row.motion X q (M R)) =
    Row.motion X (r.val*q) ((act (motion s 0 u p) 0 r)⁻¹ (M R))
  rw [move,turn,turn,move]
  have h : Child.base 0 r⁻¹ V = C r.val*V := by
    simp only [V,Child.base_apply,map_div₀,sub_var,inv_inv,mul_zero,map_zero,add_zero,sub_const]
    ring
  simp only [Child.base_apply,map_add,map_mul,sub_const] at h ⊢
  rw [h]
  congr 1
  ring

#print axioms scale_const
end ConcreteF.Windows.PoleWork
