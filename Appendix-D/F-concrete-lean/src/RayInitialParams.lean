import RayInitialLoss
import RayMatrixParams

/-! Exact numerical checks for the losses in Note D, §6. -/
open ConcreteF.RayMatrix
noncomputable section
namespace ConcreteF.RayInitial
variable {u D M L m : ℕ} {η δ q : ℝ}

theorem tiny (hp : 0 < δ) (small : δ ≤ 1/8) : 10*δ^6 ≤ δ := by
  have h : 10*δ^5 ≤ 1 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le small 5) (by norm_num : (0:ℝ) ≤ 10)).trans
      (by norm_num)
  linarith only [mul_le_mul_of_nonneg_right h hp.le]

theorem enough (size : Sizes η δ D M L m) (margin : 76*η ≤ q) :
    36*η+2*δ ≤ q/2 := by
  linarith only [margin,size.mean_cost,sq_nonneg δ]

theorem Losses.of_sizes (size : Sizes η δ D M L m) (len : (L:ℝ)*δ^2 ≤ 1) :
    Losses η δ (δ^12) L := by
  have dp := size.pos
  have small := size.small
  have one : δ ≤ 1 := by linarith only [small]
  have d2 := mul_le_mul_of_nonneg_right small dp.le
  have d3 : 10*δ^3 ≤ 1 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dp.le small 3)
      (by norm_num : (0:ℝ) ≤ 10)).trans (by norm_num)
  have e2 := mul_le_mul_of_nonneg_right size.eta_small size.eta_pos.le
  refine ⟨size.eta_pos,size.pos,by positivity,?_,?_,?_⟩
  · have v : δ^12 ≤ δ^1 := pow_le_pow_of_le_one dp.le one (by decide)
    linarith only [v,size.square,e2,size.eta_pos]
  · have v : δ^8 ≤ δ^2 := pow_le_pow_of_le_one dp.le one (by decide)
    linarith only [v,d2,size.square,size.pos]
  · have b : ((L:ℝ)+1)*δ^2 ≤ 2 := by linarith only [len,d2,small]
    linarith only [mul_le_mul_of_nonneg_right b (pow_nonneg dp.le 4),
      mul_le_mul_of_nonneg_right d3 dp.le]

theorem Losses.inverse (hu : 8 ≤ u) :
    Losses (u:ℝ)⁻¹ (((u:ℝ)⁻¹)^10) ((((u:ℝ)⁻¹)^10)^12) (u^20) := by
  apply Losses.of_sizes (Sizes.inverse hu)
  rw [precision_eq]
  exact mul_inv_le_one

#print axioms Losses.inverse
#print axioms enough
#print axioms tiny
end ConcreteF.RayInitial
