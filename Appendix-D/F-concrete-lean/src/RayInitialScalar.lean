import RayMatrixDefs

/-!
# Scalar part of the richness loss, Note D §6

Dilate h by r/a, with r in the earlier law. Then the event detecting
one anchor is bounded by the earlier profile on a low profile set.
A pointwise quadratic inequality suffices for the final comparison.
-/
open scoped Classical
open ConcreteF.Final ConcreteF.RayLaw
open ConcreteF.RayMatrix (Scale UnitBound Binary)
noncomputable section
namespace ConcreteF.RayInitial

variable {k : Type*} [Field k] {R Q H : Law k} {f : k → ℝ} {η ω : ℝ} {a : k}

def profile (Q : Law k) (f : k → ℝ) (h : k) := Q.avg (fun r => f (h*r))

def rich (A : Finset k) (Q : Law k) (η : ℝ) (color : Fin 4) (h : k)
    (vals : k → Fin 4) :=
  (∃ a ∈ A, vals a = color) ∧
  4*η ≤ profile Q (fun t => flag (vals t = color)) h ∧
  profile Q (fun t => flag (vals t = color)) h ≤ 1-4*η

def drift (R Q : Law k) (f : k → ℝ) (h : k) := (profile R f h-profile Q f h)^2

def low (Q : Law k) (f : k → ℝ) (a : k) (η : ℝ) (h : k) :=
  f (h*a) = 1 ∧ profile Q f h ≤ 4*η

def Moves (H R Q : Law k) (ω : ℝ) (a : k) : Prop :=
  ∀ r ∈ R.support, Scale H ω (r/a) ∧ Scale Q ω (r/a)

omit [Field k] in
theorem binary_nn (b : Binary f) (x : k) : 0 ≤ f x := by
  rcases b x with h | h <;> simp [h]

omit [Field k] in
theorem binary_unit (b : Binary f) : UnitBound f := by
  intro x
  rcases b x with h | h <;> simp [h]

theorem test_unit {J : Type*} (P : J → Prop) : UnitBound (fun x => flag (P x)) := by
  intro x
  exact (abs_of_nonneg (flag_nn _)).trans_le (flag_le _)

theorem prof_scale (b : UnitBound f) {r : k} (s : Scale Q ω r) (h : k) :
    |profile Q f (r*h)-profile Q f h| ≤ ω := by
  have e := s (fun t => f (h*t)) (fun _ => b _)
  simp only [profile,mul_assoc,mul_left_comm r h]
  exact e

theorem low_shift (b : Binary f) (nz : a ≠ 0) {r : k} (sh : Scale H ω (r/a))
    (sq : Scale Q ω (r/a)) :
    H.avg (fun h => flag (low Q f a η h)) ≤
      H.avg (fun h => flag (profile Q f h ≤ 4*η+ω)*f (h*r)) + ω := by
  have z := abs_le.mp (sh _ (test_unit (low Q f a η)))
  have e : H.avg (fun h => flag (low Q f a η (r/a*h))) ≤
      H.avg (fun h => flag (profile Q f h ≤ 4*η+ω)*f (h*r)) := by
    apply H.avg_mono
    intro h _
    by_cases t : low Q f a η (r/a*h)
    · have hr : r/a*h*a = h*r := by rw [mul_right_comm,div_mul_cancel₀ _ nz,mul_comm]
      have hx := t.1
      rw [hr] at hx
      have hy : profile Q f h ≤ 4*η+ω := by
        linarith [(abs_le.mp (prof_scale (binary_unit b) sq h)).1,t.2]
      rw [flag_true t,flag_true hy,hx,one_mul]
    · rw [flag_false t]
      exact mul_nonneg (flag_nn _) (binary_nn b _)
  linarith [z.1]

theorem quad (hp : 0 < η) (x y : ℝ) (ho : 0 ≤ ω) :
    flag (y ≤ 4*η+ω)*x ≤ 4*η+ω+η/8 + 2/η*(x-y)^2 := by
  by_cases hy : y ≤ 4*η+ω
  · rw [flag_true hy,one_mul]
    apply le_of_mul_le_mul_left _ hp
    rw [mul_add η,← mul_assoc η (2/η),mul_div_cancel₀ _ hp.ne']
    nlinarith [sq_nonneg (x-y-η/4),mul_le_mul_of_nonneg_left hy hp.le]
  · rw [flag_false hy,zero_mul]
    positivity

theorem low_hit (hp : 0 < η) (ho : 0 ≤ ω) (b : Binary f) (nz : a ≠ 0)
    (moves : Moves H R Q ω a) :
    H.avg (fun h => flag (low Q f a η h)) ≤
      (4*η+2*ω+η/8) + 2/η*H.avg (drift R Q f) := by
  let B := fun h => flag (profile Q f h ≤ 4*η+ω)
  have le : H.avg (fun h => flag (low Q f a η h)) ≤
      R.avg (fun r => H.avg (fun h => B h*f (h*r)) + ω) := by
    apply le_trans (R.avg_const _).symm.le
    exact R.avg_mono fun r hr => low_shift b nz (moves r hr).1 (moves r hr).2
  rw [R.avg_add,R.avg_const,R.swap H (fun r h => B h*f (h*r))] at le
  simp only [R.mul_avg] at le
  have e : H.avg (fun h => B h*profile R f h) ≤
      H.avg (fun h => 4*η+ω+η/8 + 2/η*drift R Q f h) :=
    H.avg_mono fun h _ => quad hp _ _ ho
  rw [H.avg_add,H.avg_const,H.mul_avg] at e
  exact le.trans ((add_le_add_left e ω).trans (by linarith))

#print axioms low_hit
end ConcreteF.RayInitial
