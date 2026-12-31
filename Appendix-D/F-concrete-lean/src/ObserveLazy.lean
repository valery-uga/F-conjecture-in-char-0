import ObservePenalty

/-! A half-step of an average controls the mean squared displacement. -/
open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.TriEnergy.Spectral
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 700000
variable {k G A : Type*} [Field k] [CommGroup G] [Fintype A] {T : Table k}
    (D : G →* Posn k) {q : A → ℝ} {f : T.Point → ℝ}

def half (q : A → ℝ) (x : A → G) : Op G := (1/2:ℝ) • (1 + P q x)

def variation (T : Table k) (D : G →* Posn k) (q : A → ℝ) (x : A → G) (f : T.Point → ℝ) :=
  wgt q (fun a => sqNorm T (shift T (D (x a)) f - f))

theorem half_norm (hq : IsLaw q) (x : A → G) (hf : FiniteVec T f) :
    rootNorm T (applyOp T D (half q x) f) ≤ rootNorm T f := by
  rw [half,map_smul,LinearMap.smul_apply,map_add,LinearMap.add_apply,apply_one,rootNorm_smul,
    abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  have a := rootNorm_add_le T hf (apply_finite T D (P q x) hf)
  linarith only [a,rootNorm_P T D hq x hf]

theorem variance (hq : IsLaw q) (x : A → G) (hf : FiniteVec T f) :
    variation T D q x f = 2 * sqNorm T f - 2 * pair T (applyOp T D (P q x) f) f := by
  rw [apply_P,pair_mix_left T q (fun a => hf.shift (D (x a)))]
  unfold variation
  generalize h : (fun a => pair T (shift T (D (x a)) f) f) = z
  rw [← hq.const (2 * sqNorm T f),←mul_wgt q z 2]
  simp only [wgt,←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [←h,sqNorm_sub T (hf.shift _) hf,sqNorm_shift]
  ring

theorem half_drop (hq : IsLaw q) (x : A → G) (hf : FiniteVec T f) :
    variation T D q x f ≤ 4*(sqNorm T f - sqNorm T (applyOp T D (half q x) f)) := by
  rw [variance D hq x hf,half,map_smul,LinearMap.smul_apply,map_add,LinearMap.add_apply,
    apply_one,sqNorm_smul,sqNorm_add T hf (apply_finite T D _ hf),pair_comm T f]
  linarith only [sqNorm_P T D hq x hf]

#print axioms half_drop
end ConcreteF.Windows.Observe
