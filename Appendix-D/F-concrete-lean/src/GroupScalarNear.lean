import GroupAxis

/-! Scalar bounds on the three factors of a centered affine motion. -/
open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.Motions
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 650000
variable {k : Type*} [Field k] (v : AbsoluteValue k ℝ) {x y : k} {r : ℝ}

theorem near_inv (h : v (x-1) ≤ r) (lo : r ≤ 1/2) :
    v (x⁻¹-1) ≤ 2*r := by
  have d := (near_flip v h).trans lo
  have p : 1/2 ≤ v x := by
    have a := v.add_le (1-x) x
    rw [sub_add_cancel,map_one] at a
    linarith
  have ne : x ≠ 0 := by intro e; rw [e,map_zero] at p; norm_num at p
  have eq : v (x⁻¹-1)*v x ≤ r := by
    rw [←map_mul,sub_mul,inv_mul_cancel₀ ne,one_mul]
    exact near_flip v h
  nlinarith only [p,eq,v.nonneg (x⁻¹-1)]

theorem near_times (h : v (x-1) ≤ r) (l : v (y-1) ≤ r) (lo : r ≤ 1) :
    v (x*y-1) ≤ 3*r := by
  rw [←neg_sub,v.map_neg]
  exact (near_product v h lo (near_flip v l)).trans_eq (by ring)

theorem near_center {t c : k} (h : v (x-1) ≤ r) (l : v t ≤ r) :
    v (t-(1-x)*(-c)) ≤ r*(1+v c) := by
  refine (map_sub_le_add v _ _).trans ?_
  rw [map_mul,v.map_neg,mul_add,mul_one]
  exact add_le_add l (mul_le_mul_of_nonneg_right (near_flip v h) (v.nonneg _))

#print axioms near_inv
end ConcreteF.Windows.Observe
