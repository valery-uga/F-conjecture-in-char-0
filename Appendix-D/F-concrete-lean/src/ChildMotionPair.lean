import ChildMotionDefs
import JointWindow

open scoped Classical
open ConcreteF.Motions ConcreteF.TriEnergy
open RationalSections.LabelHeight (sub sub_comp sub_const sub_var)
noncomputable section
namespace ConcreteF.Child
set_option Elab.async false
set_option maxHeartbeats 400000
set_option maxRecDepth 3500
set_option exponentiation.threshold 2048
attribute [local irreducible] ConcreteF.dimD ConcreteF.primeP
variable {k : Type*} [Field k]

theorem turn_row (c m b : k) (q r : kˣ) :
    base c q * rowOp m b r * (base c q)⁻¹ =
      rowOp (m+(q.val-1)*(m+c)) b r := by
  rw [mul_inv_eq_iff_eq_mul]
  unfold base rowOp rowMap
  rw [motion_mul,motion_mul,mul_comm r⁻¹ q⁻¹]
  congr 1
  · simp only [Units.val_inv_eq_inv_val]
    have hq := q.ne_zero
    have hr := r.ne_zero
    field_simp
    ring
  · apply Units.ext
    simp [onUnit_val,sub_const]
  simp [sub_const]

#print axioms turn_row

theorem turn_eq (c : k) (q : kˣ) (i : Fin 2) (r : kˣ) :
    turn c q i r = rowOp (pairM k i + coeff c q i) (pairC k i) r :=
  turn_row c _ _ q r

#print axioms turn_eq

theorem trans_eq (c : k) (q : kˣ) (i : Fin 2) (s : k) :
    trans c q i s = rowShift (coeff c q i) 0 s := by
  ext1 R
  simp [trans,rowShift,rowMap,mul_comm]

#print axioms trans_eq

theorem turn_ratio (c : k) (q : kˣ) (i : Fin 2) (r : kˣ) (s : k)
    (eq : r.val = (s+1)⁻¹) :
    (Tree.pairAction k i r)⁻¹ * turn c q i r = trans c q i s := by
  rw [turn_eq,trans_eq]
  change (rowOp (pairM k i) (pairC k i) r)⁻¹ * _ = _
  rw [rowOp_ratio _ _ _ _ eq,add_sub_cancel_left,sub_self]

#print axioms turn_ratio

theorem trans_zero (c : k) (q : kˣ) (i : Fin 2) : trans c q i 0 = 1 := by
  rw [trans_eq,rowShift_zero]

theorem trans_add (c : k) (q : kˣ) (i : Fin 2) (s t : k) :
    trans c q i (s+t) = trans c q i s * trans c q i t := by
  rw [trans_eq,trans_eq,trans_eq,rowShift_add]

theorem turn_conj (c : k) (q : kˣ) (i : Fin 2) (r : kˣ) (s : k) :
    turn c q i r * trans c q i s * (turn c q i r)⁻¹ = trans c q i (r.val*s) := by
  rw [turn_eq,trans_eq,trans_eq,rowOp_rowShift_conj]

theorem turn_pair (c : Ground) (q : Groundˣ) (i : Fin 2) :
    JointWindow.Pair (trans c q i) (Tree.pairAction Ground i) (turn c q i) :=
  ⟨trans_zero c q i,trans_add c q i,turn_conj c q i,turn_ratio c q i⟩

#print axioms turn_pair
end ConcreteF.Child
