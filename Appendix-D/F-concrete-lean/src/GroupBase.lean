import GroupTranslations

/-! Base translations fixing one affine label, and their two normalizers. -/
open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.Motions ConcreteF.SecondChart
open ConcreteF.TwoCenter (dilation dilation_apply)
open ConcreteF.Windows.Regular (parentRow)
open RationalSections.LabelHeight (sub sub_const lin)
open RatFunc (C X)
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 800000
set_option maxRecDepth 4500
variable {k : Type*} [Field k]

def baseAt (y : Pt k) (t : k) := rowMap t (-(t*y.1)) 1

theorem baseAt_zero (y : Pt k) : baseAt y 0 = 1 := by
  simp [baseAt,rowMap_id]

theorem baseAt_add (y : Pt k) (s t : k) :
    baseAt y (s+t) = baseAt y s * baseAt y t := by
  simp only [baseAt,rowMap_mul,Units.val_one,one_mul]
  congr 1
  ring

theorem baseAt_apply (y : Pt k) (t : k) (R : RatFunc k) :
    baseAt y t R = C (-(t*y.1)) + sub 1 t R := by
  simp [baseAt,rowMap,motion_apply]

theorem baseAt_fix (y : Pt k) (t : k) :
    baseAt y t (sec y) = sec y := by
  rw [baseAt,sec,rowMap_lin,Units.val_one]
  ring_nf

theorem baseAt_pair (y : Pt k) (t : k) (R : RatFunc k) :
    baseAt y t R = sec y + sub 1 t (R-sec y) := by
  have h := baseAt_fix y t
  rw [baseAt_apply] at h
  rw [baseAt_apply,map_sub]
  linear_combination h

theorem baseAt_dilate (y : Pt k) (t : k) (r : kˣ) :
    dilation (sec y) r * baseAt y t = baseAt y t * dilation (sec y) r := by
  ext1 R
  simp only [Equiv.Perm.mul_apply,baseAt_pair,dilation_apply,map_add,map_mul,sub_const,map_sub]
  ring

theorem baseAt_scale (y : Pt k) (m c t : k) (r : kˣ) :
    rowOp m c r * baseAt y t = baseAt y (r.val*t) * rowOp m c r := by
  simp only [rowOp,baseAt,rowMap_mul,Units.val_one,one_mul,mul_one]
  congr 1 <;> ring

theorem centered_parent (y z : Pt k) (r : kˣ) (R : RatFunc k) :
    parentRow y z r R = sec y +
      C r.val * sub r⁻¹ ((1-(r⁻¹).val)*(-sideM y z)) (R-sec y) := by
  have h := Regular.fix_y y z r
  unfold parentRow at h ⊢
  rw [Child.row_apply,Child.base_apply] at h
  rw [Child.row_apply,Child.base_apply,map_sub]
  linear_combination h

#print axioms centered_parent
end ConcreteF.Windows.Observe
