import RayMatrix
import CRTArithmetic

/-!
# Exact reciprocal parameters in the singleton construction

Use u as the reciprocal of η. The scalar stage count, dimension,
pair cap, outer count and inverse tolerances are all charged to P.
The entire list of integer translations is charged to E.
-/
open ExplicitCurve (P E)
open ConcreteF.CRT
noncomputable section
namespace ConcreteF.RayMatrix

variable {u : ℕ}

theorem Sizes.inverse (hu : 8 ≤ u) :
    Sizes (u:ℝ)⁻¹ (((u:ℝ)⁻¹)^10) (4*u^20) (recordCount (4*u^20)) (u^20) (16*u^2) := by
  have h : (8:ℝ) ≤ u := by exact_mod_cast hu
  have hp : 0 < (u:ℝ) := by linarith only [h]
  have s : (u:ℝ)⁻¹ ≤ 1/8 := by rw [one_div]; exact inv_anti₀ (by norm_num) h
  have t : ((u:ℝ)⁻¹)^10 ≤ 1/8 :=
    (pow_le_pow_left₀ (by positivity) s 10).trans (by norm_num)
  refine ⟨⟨by positivity,t,?_,le_rfl⟩,by positivity,s,le_rfl,?_,?_⟩
  · push_cast
    field_simp
    norm_num
  · push_cast
    field_simp
    norm_num
  · push_cast
    field_simp
    norm_num

theorem small_parameters (hu : 128 ≤ u) :
    u^20 ≤ P u ∧ 4*u^20 ≤ P u ∧ 16*u^2 ≤ P u ∧
    u^80 ≤ P u ∧ u^120 ≤ P u := by
  have p : 0 < u := by omega
  have pow (i : ℕ) (hi : i ≤ 128) : u^i ≤ P u :=
    (Nat.pow_le_pow_right p (hi.trans hu)).trans (self_pow_le_P (by omega))
  have dimension : 4*u^20 ≤ u^21 := by
    rw [pow_succ' u 20]
    exact Nat.mul_le_mul_right _ (by omega)
  have cap : 16*u^2 ≤ u^3 := by
    rw [pow_succ' u 2]
    exact Nat.mul_le_mul_right _ (by omega)
  exact ⟨pow _ (by decide),dimension.trans (pow _ (by decide)),cap.trans (pow _ (by decide)),
    pow _ (by decide),pow _ (by decide)⟩

theorem record_bound (hu : 128 ≤ u) : recordCount (4*u^20) ≤ E u := by
  have h : 2 ≤ u := by omega
  have dim := Within.single h (small_parameters hu).2.1
  have base := ((Within.start h h).mul dim).add (Within.start h (show 1 ≤ u by omega))
  have cells := base.pow dim
  exact (cells.pow cells).pay (by omega)

theorem precision_eq (u : ℕ) : (((u:ℝ)⁻¹)^10)^2 = (↑(u^20:ℕ) : ℝ)⁻¹ := by
  rw [← pow_mul,Nat.cast_pow,inv_pow]

theorem outer_precision_eq (u : ℕ) : (((u:ℝ)⁻¹)^10)^12 = (↑(u^120:ℕ) : ℝ)⁻¹ := by
  rw [← pow_mul,Nat.cast_pow,inv_pow]

#print axioms Sizes.inverse
#print axioms small_parameters
#print axioms record_bound
end ConcreteF.RayMatrix
