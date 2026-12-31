import RayMatrixEndpoints

/-! # Replacing both inputs in the two bilinear terms -/
open scoped Classical
open ConcreteF.Final ConcreteF.RayLaw
noncomputable section
namespace ConcreteF.RayMatrix

variable {k : Type*} [Field k] {H Z : Law k} {K : k → k → ℝ}
  {a b p f : k → ℝ} {e : ℝ} {x y : k}

def form (H Z : Law k) (K : k → k → ℝ) (a b : k → ℝ) :=
  H.avg (fun h => op Z K a h * b h)

def off (a : k → ℝ) := fun h => 1-a h

theorem form_swap (H Z : Law k) (K : k → k → ℝ) (a b : k → ℝ) :
    form H Z K a b = form Z H (Function.swap K) b a := by
  simp only [form,op,← Z.avg_mul,← H.avg_mul]
  rw [H.swap]
  refine Z.congr fun z _ => H.congr fun h _ => ?_
  exact mul_right_comm _ _ _

theorem form_off (H Z : Law k) (K : k → k → ℝ) (a b : k → ℝ) :
    form H Z K a (off b) = H.avg (op Z K a) - form H Z K a b := by
  simp only [form,off,mul_sub,mul_one,H.avg_sub]

theorem form_left (hb : UnitBound b) (he : 0 ≤ e) (small : opSq H Z K (a-p) ≤ e^2) :
    |form H Z K a b - form H Z K p b| ≤ e := by
  unfold form
  rw [← H.avg_sub]
  have h := mean_abs H (g := op Z K (a-p)) he small
  refine (avg_abs H _).trans ((H.avg_mono fun x _ => ?_).trans h)
  rw [← sub_mul,abs_mul,op_sub]
  exact mul_le_of_le_one_right (abs_nonneg _) (hb x)

theorem form_right (hb : UnitBound b) (he : 0 ≤ e)
    (small : opSq Z H (Function.swap K) (a-p) ≤ e^2) :
    |form H Z K b a - form H Z K b p| ≤ e := by
  rw [form_swap H Z K b a,form_swap H Z K b p]
  exact form_left hb he small

omit [Field k] in
theorem Binary.off_unit (bin : Binary f) : UnitBound (off f) := by
  intro z
  unfold off
  rcases bin z with h|h <;> simp [h]

theorem form_lower (bin : Binary f) (hp : UnitBound p)
    (he : 0 ≤ e) (sx : err H Z K f p x ≤ e^2) (sy : err H Z K f p y ≤ e^2) :
    H.avg (op Z K p) ≤ form H Z K (tau x f) (off (tau x f)) +
      form H Z K (tau y f) (tau y f) + 4*e := by
  have sx1 : opSq H Z K (tau x f - p) ≤ e^2 :=
    (le_add_of_nonneg_right (opSq_nn Z H (Function.swap K) _)).trans sx
  have sx2 : opSq Z H (Function.swap K) (tau x f - p) ≤ e^2 :=
    (le_add_of_nonneg_left (opSq_nn H Z K _)).trans sx
  have sy1 : opSq H Z K (tau y f - p) ≤ e^2 :=
    (le_add_of_nonneg_right (opSq_nn Z H (Function.swap K) _)).trans sy
  have sy2 : opSq Z H (Function.swap K) (tau y f - p) ≤ e^2 :=
    (le_add_of_nonneg_left (opSq_nn H Z K _)).trans sy
  have hu : UnitBound (off (tau x f)) := (show Binary (tau x f) from fun _ => bin _).off_unit
  have hy : UnitBound (tau y f) := fun _ => bin.unit _
  have l := (abs_le.mp (form_left hu he sx1)).1
  rw [form_off H Z K p] at l
  linarith only [l,(abs_le.mp (form_right hp he sx2)).2,
    (abs_le.mp (form_left hy he sy1)).1,(abs_le.mp (form_right hp he sy2)).1]

#print axioms form_lower
end ConcreteF.RayMatrix
