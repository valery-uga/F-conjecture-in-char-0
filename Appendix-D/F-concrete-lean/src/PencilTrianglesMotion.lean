import ResidualSides

/-!
# The two side actions at a horizontal edge

For y,z with the same first coordinate the inverse normalizing change
is R ↦ y + (z-y) R((x-y)/(z-y)). The two conjugacy identities are
proved as permutations on all rational functions.
-/
open scoped Classical
open RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy
open ConcreteF.SecondChart (sec Bdd det)
noncomputable section
namespace ConcreteF.Pencil
set_option maxRecDepth 4500
set_option maxHeartbeats 900000

variable {k : Type*} [Field k] {x y z : Pt k} {w : k} {u : ℕ}

def normMap (a : kˣ) (b : k) (d : kˣ) (y : Pt k) :=
  motion a b (Units.mk0 (RatFunc.C (d:k)) ((map_ne_zero _).mpr d.ne_zero)) (sec y)

theorem normMap_op (a : kˣ) (b : k) (d : kˣ) (y : Pt k)
    {m c M C : k} (hm : (a:k)*M = b+m) (hc : M*y.1+C = y.2+(d:k)*c) (r : kˣ) :
    normMap a b d y * rowOp m c r = rowOp M C r * normMap a b d y := by
  unfold normMap rowOp rowMap
  rw [motion_mul,motion_mul,mul_comm r⁻¹ a]
  congr 1
  · rw [show m = (a:k)*M-b by linear_combination -hm, Units.val_inv_eq_inv_val]
    have nr := r.ne_zero
    field_simp
    ring
  · apply Units.ext
    simp only [Units.val_mul,onUnit_val,Units.val_mk0,sub_const,mul_comm]
  · rw [show C = y.2+(d:k)*c-M*y.1 by linear_combination hc]
    have nr : RatFunc.C (r:k) ≠ 0 := (map_ne_zero _).mpr r.ne_zero
    simp only [sec,lin,Units.val_mk0,Units.val_inv_eq_inv_val,sub_const,
      map_add,map_mul,sub_var,map_div₀,map_inv₀,map_sub,map_one]
    field_simp
    ring

structure Flat (x y z : Pt k) : Prop where
  row : z.1 = y.1
  edge : z.2 ≠ y.2
  out : x.1 ≠ y.1

theorem flat_of_det (eq : z.1 = y.1) (h : det x y z ≠ 0) : Flat x y z := by
  unfold det at h
  rw [eq,sub_self,mul_zero,zero_sub,neg_ne_zero] at h
  exact ⟨eq,sub_ne_zero.mp (right_ne_zero_of_mul h),sub_ne_zero.mp (left_ne_zero_of_mul h)⟩

namespace Flat
variable (p : Flat x y z)
def unitD : kˣ := Units.mk0 (z.2-y.2) (sub_ne_zero.mpr p.edge)
def unitA : kˣ := Units.mk0 ((x.1-y.1)/(z.2-y.2))
  (div_ne_zero (sub_ne_zero.mpr p.out) (sub_ne_zero.mpr p.edge))
def back := normMap p.unitA ((x.2-y.2)/(z.2-y.2)) p.unitD y

theorem depth (hx : Bdd w u x) (hy : Bdd w u y) (hz : Bdd w u z) :
    small w (u+2) p.back := by
  apply small_motion
  · rw [unitA,Units.val_mk0,map_div₀,map_sub,map_sub]
    exact opSet_div (opSet_sub hx.1 hy.1) (opSet_sub hz.2 hy.2)
  · rw [map_div₀,map_sub,map_sub]
    exact opSet_div (opSet_sub hx.2 hy.2) (opSet_sub hz.2 hy.2)
  · rw [Units.val_mk0,unitD,Units.val_mk0,map_sub]
    exact opSet_mono _ (Nat.le_succ _) (opSet_sub hz.2 hy.2)
  exact hy.sec_mem

theorem at_zero : p.back 0 = sec y := by
  simp [back,normMap]

theorem at_one : p.back 1 = sec z := by
  simp only [back,normMap,motion_apply,Units.val_mk0,unitD,map_one,mul_one,sec,lin,p.row,map_sub]
  ring

theorem at_X : p.back RatFunc.X = sec x := by
  have nz : RatFunc.C (z.2-y.2) ≠ 0 := (map_ne_zero _).mpr (sub_ne_zero.mpr p.edge)
  simp only [back,normMap,motion_apply,Units.val_mk0,unitD,unitA,sub_var,map_div₀,sec,lin]
  rw [mul_add,←mul_assoc,mul_div_cancel₀ _ nz,mul_div_cancel₀ _ nz]
  simp only [map_sub]
  ring

theorem left (r : kˣ) :
    p.back * rowOp 0 0 r = rowOp (sideM y x) (sideC y x) r * p.back := by
  apply normMap_op
  · have hx := sub_ne_zero.mpr p.out
    have hz := sub_ne_zero.mpr p.edge
    rw [unitA,Units.val_mk0,sideM]
    field_simp
    ring
  rw [side_left,mul_zero,add_zero]

theorem right (r : kˣ) :
    p.back * rowOp (-1) 1 r = rowOp (sideM z x) (sideC z x) r * p.back := by
  apply normMap_op
  · have hx := sub_ne_zero.mpr p.out
    have hz := sub_ne_zero.mpr p.edge
    rw [unitA,Units.val_mk0,sideM,p.row]
    field_simp
    ring
  rw [← p.row,side_left,unitD,Units.val_mk0]
  ring

theorem conjugate (i : Fin 2) (r : kˣ) :
    p.back * rowOp (pairM k i) (pairC k i) r =
      rowOp (![sideM y x,sideM z x] i) (![sideC y x,sideC z x] i) r * p.back := by
  fin_cases i
  · exact p.left r
  exact p.right r

end Flat

#print axioms Flat.conjugate
#print axioms Flat.depth
#print axioms Flat.at_X
end ConcreteF.Pencil
