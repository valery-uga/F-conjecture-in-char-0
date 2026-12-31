import FRMomEnergyRow

/-!
# Shifts parallel to the rows and changes of center

All identities are equalities in the full group of positions. They
therefore act on arbitrary labels and on the entire finite table.
-/
open scoped Classical
open ConcreteF.Final ConcreteF.Motions
noncomputable section
namespace ConcreteF.TriEnergy

variable {k : Type*} [Field k]

def rowShift (m c s : k) : Posn k := rowMap (s*m) (s*c) 1

theorem rowShift_zero (m c : k) : rowShift m c 0 = 1 := by
  rw [rowShift,zero_mul,zero_mul,rowMap_id]

theorem rowShift_add (m c s t : k) :
    rowShift m c (s+t) = rowShift m c s * rowShift m c t := by
  rw [rowShift,rowShift,rowShift,rowMap_mul,Units.val_one,one_mul,one_mul,one_mul,
    add_mul,add_mul]

theorem rowShift_neg (m c s : k) : rowShift m c (-s) = (rowShift m c s)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← rowShift_add,neg_add_cancel,rowShift_zero]

theorem rowShift_comm (m c s n b t : k) :
    rowShift m c s * rowShift n b t = rowShift n b t * rowShift m c s := by
  rw [rowShift,rowShift,rowMap_mul,rowMap_mul,Units.val_one,one_mul,one_mul,one_mul,one_mul]
  congr 1 <;> ring

theorem rowShift_commute (m c s n b t : k) :
    Commute (rowShift m c s) (rowShift n b t) := rowShift_comm m c s n b t

theorem rowOp_rowShift (m c n b : k) (r : kˣ) (s : k) :
    rowOp m c r * rowShift n b s = rowShift n b (r.val*s) * rowOp m c r := by
  rw [rowShift,rowShift,rowOp,rowMap_mul,rowMap_mul,Units.val_one,one_mul,one_mul,
    mul_one,one_mul]
  congr 1 <;> ring

theorem rowOp_rowShift_conj (m c n b : k) (r : kˣ) (s : k) :
    rowOp m c r * rowShift n b s * (rowOp m c r)⁻¹ = rowShift n b (r.val*s) := by
  rw [rowOp_rowShift,mul_inv_cancel_right]

theorem rowOp_change (m c m' c' : k) (r : kˣ) :
    rowOp m' c' r = rowShift (m'-m) (c'-c) (1-r.val) * rowOp m c r := by
  rw [rowOp,rowShift,rowOp,rowMap_mul,Units.val_one,one_mul,one_mul,one_mul]
  congr 1 <;> ring

theorem rowOp_inv (m c : k) (r : kˣ) : rowOp m c r⁻¹ = (rowOp m c r)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← rowOp_mul,inv_mul_cancel,rowOp_one]

theorem rowOp_ratio (m c m' c' : k) {r : kˣ} {s : k}
    (eq : r.val = (s+1)⁻¹) :
    (rowOp m c r)⁻¹ * rowOp m' c' r = rowShift (m'-m) (c'-c) s := by
  have key : (r⁻¹).val*(1-r.val) = s := by
    rw [mul_sub,mul_one,← Units.val_mul,inv_mul_cancel,Units.val_one,
      Units.val_inv_eq_inv_val,eq,inv_inv,add_sub_cancel_right]
  rw [rowOp_change m c m' c',← mul_assoc,← rowOp_inv,rowOp_rowShift,key,
    mul_assoc,← rowOp_mul,inv_mul_cancel,rowOp_one,mul_one]

theorem rowShift_small {w m c s : k} {d : ℕ}
    (hm : RatFunc.C m ∈ opSet w d) (hc : RatFunc.C c ∈ opSet w d)
    (hs : RatFunc.C s ∈ opSet w d) :
    small w (d+2) (rowShift m c s) := by
  unfold rowShift
  apply rowMap_small
  · rw [map_mul]; exact opSet_mul hs hm
  · rw [map_mul]; exact opSet_mul hs hc
  rw [Units.val_one,map_one]
  exact opSet_one _ _

#print axioms rowShift_add
#print axioms rowShift_comm
#print axioms rowOp_rowShift_conj
#print axioms rowOp_change
#print axioms rowOp_ratio
#print axioms rowShift_small
end ConcreteF.TriEnergy
