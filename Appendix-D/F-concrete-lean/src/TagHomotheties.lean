import TagMulPrice

/-! The two row dilations commute and their quotient is a target homothety. -/
open scoped Classical
open ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy ConcreteF.SecondChart
open ConcreteF.TwoCenter (dilation dilation_apply)
open RationalSections.LabelHeight (sub_const)
open RatFunc (C X)
noncomputable section
namespace ConcreteF.Windows.Regular
set_option maxHeartbeats 750000
set_option maxRecDepth 4000
variable {k : Type*} [Field k] {x y z : Pt k}

def parentRow (y z : Pt k) := rowOp (sideM y z) (sideC y z)
def childRow (h : Good x y z) (r : kˣ) :=
  gT h * rowOp (-(pole x y z)) 0 r * (gT h)⁻¹

theorem fix_y (y z : Pt k) (r : kˣ) : parentRow y z r (sec y) = sec y := by
  rw [parentRow,sec,rowOp_lin,side_left,sub_self,mul_zero,add_zero]

theorem comm_y (y z : Pt k) (s r : kˣ) : Commute (parentRow y z s) (dilation (sec y) r) := by
  ext1 R
  simp only [Equiv.Perm.mul_apply,dilation_apply]
  have fixed := fix_y y z s
  unfold parentRow at fixed ⊢
  simp only [Child.row_apply,Child.base_apply,map_add,map_mul,map_sub,sub_const] at fixed ⊢
  linear_combination (1 - C r.val)*fixed

theorem ratio_row (h : Good x y z) (r : kˣ) :
    childRow h r = dilation (sec y) r * parentRow y z r := by
  rw [childRow,mul_inv_eq_iff_eq_mul,mul_assoc,parentRow,← Child.chart_move h]
  ext1 R
  rw [Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,dilation_apply,
    gT_apply,gT_apply,Child.row_apply,neg_neg,mul_zero,map_zero,zero_add,map_mul,C_fixed]
  ring

theorem rows_commute (h : Good x y z) (r s : kˣ) :
    Commute (parentRow y z r) (childRow h s) := by
  rw [ratio_row]
  apply (comm_y y z r s).mul_right
  unfold Commute SemiconjBy parentRow
  rw [←rowOp_mul,←rowOp_mul,mul_comm]

theorem child_unit (h : Good x y z) : childRow h 1 = 1 := by
  rw [childRow,rowOp_one,mul_one,mul_inv_cancel]

theorem child_product (h : Good x y z) (r s : kˣ) :
    childRow h (r*s) = childRow h r * childRow h s := by
  simp only [childRow,rowOp_mul,mul_assoc,inv_mul_cancel_left]

#print axioms rows_commute
end ConcreteF.Windows.Regular
