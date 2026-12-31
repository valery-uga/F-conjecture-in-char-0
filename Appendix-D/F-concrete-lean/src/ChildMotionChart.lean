import ChildMotion
import FRMomEnergyTransport

/-! # Conjugation by the normalized chart of a distinct-slope triple -/
open scoped Classical
open ConcreteF.Motions ConcreteF.TriEnergy
open ConcreteF.SecondChart (Good gT gT_apply U sec pole tauSlope tauIntercept offset)
open RationalSections.LabelHeight (sub sub_comp sub_const sub_var)
noncomputable section
namespace ConcreteF.Child
set_option maxHeartbeats 900000

variable {k : Type*} [Field k] {x y z : k × k}

theorem row_apply (m b : k) (r : kˣ) (R : RatFunc k) :
    rowOp m b r R = RatFunc.C ((1-r.val)*b) + RatFunc.C r.val * base (-m) r R := by
  have eq : (1-r.val)*m/r.val = (1-(r⁻¹).val)*(-m) := by
    rw [Units.val_inv_eq_inv_val]
    have hr := r.ne_zero
    field_simp
    ring
  rw [rowOp,rowMap,motion_apply,Units.val_mk0,eq,base_apply]

theorem row_aff (m b : k) (r : kˣ) (Y Z R : RatFunc k) :
    rowOp m b r (Y + (Z-Y)*R) = rowOp m b r Y +
      (rowOp m b r Z - rowOp m b r Y) * base (-m) r R := by
  simp only [row_apply,base_apply,map_add,map_mul,map_sub]
  ring

theorem center_identity (h : Good x y z) :
    tauIntercept x y z - tauSlope x y z * sideM y z = pole x y z := by
  have eq : x.2 - y.2 - (x.1-y.1)*sideM y z = offset x y z := by
    linear_combination -(side_eval x y z) + (side_left y z)
  rw [tauIntercept,tauSlope,div_mul_eq_mul_div,← sub_div,mul_assoc,
    ← mul_sub,eq,mul_div_cancel_right₀ _ h.off]

theorem base_intertwine (h : Good x y z) (r : kˣ) (R : RatFunc k) :
    U h (base (pole x y z) r R) = base (-sideM y z) r (U h R) := by
  simp only [U,base_apply,sub_comp,Units.val_mk0]
  rw [mul_comm r⁻¹]
  congr 2
  linear_combination (1-(r⁻¹).val) * (center_identity h).symm

theorem chart_move (h : Good x y z) (r : kˣ) :
    gT h * base (pole x y z) r = rowOp (sideM y z) (sideC y z) r * gT h := by
  ext1 R
  have fy : rowOp (sideM y z) (sideC y z) r (sec y) = sec y := by
    rw [sec,rowOp_lin,side_left,sub_self,mul_zero,add_zero]
  have fz : rowOp (sideM y z) (sideC y z) r (sec z) = sec z := by
    rw [sec,rowOp_lin,side_right _ _ h.zy,sub_self,mul_zero,add_zero]
  rw [Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,gT_apply,gT_apply,row_aff,fy,fz,base_intertwine]

theorem chart_conj (h : Good x y z) (r : kˣ) :
    gT h * base (pole x y z) r * (gT h)⁻¹ = rowOp (sideM y z) (sideC y z) r := by
  rw [chart_move,mul_inv_cancel_right]

#print axioms center_identity
#print axioms chart_move
#print axioms chart_conj
end ConcreteF.Child
