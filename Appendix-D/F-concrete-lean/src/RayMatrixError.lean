import RayMatrixVariance

/-! # From the translation estimate to small error on average -/

open scoped Classical
open ConcreteF.Final ConcreteF.RayLaw
noncomputable section
namespace ConcreteF.RayMatrix

variable {k : Type*} [Field k] {T X H Z : Law k} {f : k → ℝ}
    {δ η : ℝ} {M D L m : ℕ} {K : k → k → ℝ}

def err (H Z : Law k) (K : k → k → ℝ) (f p : k → ℝ) (x : k) :=
  opSq H Z K (tau x f-p) + opSq Z H (Function.swap K) (tau x f-p)

theorem contraction (H Z : Law k) (hk : Kernel K) (a : k → ℝ) :
    opSq H Z K a ≤ moment Z a := by
  refine H.avg_le fun h _ => (avg_square Z _).trans (Z.avg_mono fun z _ => ?_)
  rw [mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (hk _ _))

theorem opSq_triangle (H Z : Law k) (K : k → k → ℝ) (a b c : k → ℝ) :
    opSq H Z K (a-c) ≤ 2*(opSq H Z K (b-a) + opSq H Z K (b-c)) := by
  simp only [opSq,op_sub]
  rw [← H.avg_add,← H.mul_avg]
  apply H.avg_mono
  intro h _
  linarith only [sq_nonneg (op Z K a h + op Z K c h - 2*op Z K b h)]

theorem op_of_mean (Z T : Law k) (K : k → k → ℝ) (f : k → ℝ) (x h : k) :
    op Z K (tau x (mean T f - f)) h =
      T.avg (fun s => op Z K (tau x (tau s f-f)) h) := by
  unfold op
  rw [T.swap]
  apply Z.congr
  intro z _
  simp only [tau,Pi.sub_apply,mean,T.mul_avg,T.avg_sub,T.avg_const]

theorem dSq_mean (X H Z T : Law k) (K : k → k → ℝ) (f : k → ℝ) :
    dSq X H Z K (mean T f - f) ≤ T.avg (fun s => dSq X H Z K (tau s f - f)) := by
  unfold dSq
  rw [T.swap]
  apply X.avg_mono
  intro x _
  unfold opSq
  rw [T.swap]
  apply H.avg_mono
  intro h _
  rw [op_of_mean]
  exact avg_square T _

theorem one_side (hk : Kernel K) (X H Z T : Law k) (f : k → ℝ) :
    X.avg (fun x => opSq H Z K (tau x f - mean X f)) ≤
      2*(dSq X H Z K (mean T f - f) + variance Z X (mean T f) (mean X f)) := by
  rw [dSq,variance,← X.avg_add,← X.mul_avg]
  refine X.avg_mono fun x _ => ?_
  rw [tau_sub]
  exact (opSq_triangle H Z K _ (tau x (mean T f)) _).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (contraction H Z hk _)) (by norm_num))

variable [CharZero k]

theorem mean_bound (count : Counts δ D M) (stage : Stage T X H Z δ M)
    (hk : Kernel K) (hom : Homogeneous K) (hf : UnitBound f) :
    dSq X H Z K (mean T f - f) ≤ 197*δ^2 :=
  (dSq_mean X H Z T K f).trans (T.avg_le fun _ hs => move_bound count stage hk hom hf hs)

theorem err_bound (count : Counts δ D M) (stage : Stage T X H Z δ M)
    (hk : Kernel K) (hom : Homogeneous K) (hf : UnitBound f)
    (var : variance H X (mean T f) (mean X f) + variance Z X (mean T f) (mean X f) ≤ 8*δ^2) :
    X.avg (err H Z K f (mean X f)) ≤ 804*δ^2 := by
  have hk' : Kernel (Function.swap K) := fun _ _ => hk _ _
  have hom' : Homogeneous (Function.swap K) := fun r hr _ _ => hom r hr _ _
  unfold err
  rw [X.avg_add]
  linarith only [one_side hk X H Z T f,one_side hk' X Z H T f,
    mean_bound count stage hk hom hf,mean_bound count stage.swap hk' hom' hf,var]

#print axioms err_bound
end ConcreteF.RayMatrix
