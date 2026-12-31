import ResidualDisc
import ResidualCells

/-! # Translation invariance inside a disk and loss in its outer annulus -/

open MeasureTheory Set Metric
noncomputable section
namespace ConcreteF.TriEnergy.Residual

theorem discLaw_uniform (c : ℂ) (r : ℝ) : UniformOn (discLaw c r) (closedBall c r) := by
  intro s t hs ht a b z e
  have pre : (fun x : ℂ => x+z) ⁻¹' t = s := by
    rw [← e,preimage_image_eq _ (fun _ _ h => add_right_cancel h)]
  rw [discLaw_apply _ _ hs,discLaw_apply _ _ ht,inter_eq_self_of_subset_left a,
    inter_eq_self_of_subset_left b]
  exact congrArg (fun u => u / volume (closedBall c r))
    (show volume s = volume t by rw [← pre,measure_preimage_add_right])

theorem discLaw_inner (c : ℂ) {r s : ℝ} (hr : 0 < r) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    (discLaw c r).real (closedBall c (s*r)) = s^2 := by
  have h := mul_le_of_le_one_left hr.le h1
  rw [discLaw_real _ _ measurableSet_closedBall,
      inter_eq_self_of_subset_left (closedBall_subset_closedBall h),
      discVolume c (mul_nonneg h0 hr.le),discVolume c hr.le,mul_pow,mul_assoc]
  exact mul_div_cancel_right₀ _ (mul_pos (sq_pos_of_pos hr) discVolume_unit).ne'

theorem discLaw_interior (c : ℂ) {r δ : ℝ} (hr : 0 < r)
    (h0 : 0 ≤ δ) (h1 : δ ≤ 1/2) :
    (discLaw c r).real {z | (1-2*δ)*r < ‖z-c‖} ≤ 4*δ := by
  have _ := discLaw_probability c hr
  have e : {z | (1-2*δ)*r < ‖z-c‖} = (closedBall c ((1-2*δ)*r))ᶜ := by
    ext z; simp [mem_closedBall,dist_eq_norm]
  rw [e,probReal_compl_eq_one_sub measurableSet_closedBall,
    discLaw_inner c hr (by linarith) (by linarith)]
  nlinarith [sq_nonneg δ]

#print axioms discLaw_uniform
#print axioms discLaw_inner
#print axioms discLaw_interior

end ConcreteF.TriEnergy.Residual
