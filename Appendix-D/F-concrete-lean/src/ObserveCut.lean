import ObservePlan

/-! Uniformly limit supports without a factor for the number of places. -/
open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.Motions ConcreteF.Row
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 700000
variable {k : Type*} [Field k] {w : k} {b : ℕ} {g : Posn k}

theorem weighted_shift (T : Table k) (hg : small w b g) (K : ℕ)
    {f : T.Point → ℝ} (hf : FiniteVec T f) :
    rootNorm T (shift T g (f * cutoff T w b K) - f * cutoff T w b K) ≤
      rootNorm T (shift T g f - f) + (K:ℝ)⁻¹ * rootNorm T f := by
  let c := cutoff T w b K
  let V := f * (shift T g c - c)
  have fv : FiniteVec T V := hf.mul_right _
  have scaled : ∀ i, |V i| ≤ |((K:ℝ)⁻¹ • f) i| := by
    intro i
    simp only [V,c,Pi.mul_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,abs_mul]
    rw [abs_of_nonneg (by positivity : 0 ≤ (K:ℝ)⁻¹),mul_comm ((K:ℝ)⁻¹)]
    exact mul_le_mul_of_nonneg_left (cutoff_drift T hg K i) (abs_nonneg _)
  have u := rootNorm_mono T fv (hf.smul _) scaled
  rw [rootNorm_smul,abs_of_nonneg (by positivity : 0 ≤ (K:ℝ)⁻¹)] at u
  have fe := (hf.shift g).sub hf
  have v := rootNorm_mul_bound T fe (g := shift T g c) (by
    intro i
    exact (abs_of_nonneg (cutoff_unit T _ _ _ _).1).trans_le (cutoff_unit T _ _ _ _).2)
  have between := rootNorm_add_le T (fe.mul_right (shift T g c)) fv
  refine (le_of_eq ?_).trans (between.trans (add_le_add v u))
  apply congrArg (rootNorm T)
  change shift T g f * shift T g c - f * c = _ + f * (shift T g c - c)
  rw [sub_mul,mul_sub,sub_add_sub_cancel]

variable {T : Table Ground} {f : T.Point → ℝ} {K : ℕ} {τ : ℝ}
def trim (T : Table Ground) (b K : ℕ) (f : T.Point → ℝ) :=
  fun u => min ((f * cutoff T omegaK b K) u) 1

theorem trim_unit (nn : 0 ≤ f) (u : T.Point) :
    trim T b K f u ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_min (mul_nonneg (nn u) (cutoff_unit T _ _ _ u).1) zero_le_one,min_le_right _ _⟩

theorem trim_hit (ht : τ ≤ 1) (hk : 0 < K) {u : T.Point} (hu : u.1 ∈ T.core)
    (h : τ ≤ f u) : τ ≤ trim T b K f u := by
  rw [trim,Pi.mul_apply,cutoff_core T _ _ hk hu,mul_one]
  exact le_min h ht

theorem trim_support (paid : K * stepDepth b ≤ actionDepth) (u : T.Point)
    (out : u.1 ∉ T.expand omegaK actionDepth) : trim T b K f u = 0 := by
  have h := fun a => out (expand_mono T omegaK paid a)
  rw [trim,Pi.mul_apply,cutoff_support T _ _ _ u h,mul_zero,min_eq_left zero_le_one]

theorem trim_finite (hf : FiniteVec T f) : FiniteVec T (trim T b K f) :=
  (hf.mul_right _).min_one

theorem trim_norm (hf : FiniteVec T f) (nn : 0 ≤ f) :
    sqNorm T (trim T b K f) ≤ sqNorm T f := by
  rw [←rootNorm_sq,←rootNorm_sq]
  refine pow_le_pow_left₀ (rootNorm_nn _ _) (le_trans ?_ (cutoff_norm T omegaK b K hf)) _
  refine rootNorm_mono T (trim_finite hf) (hf.mul_right _) fun i => ?_
  rw [abs_of_nonneg (trim_unit nn i).1]
  exact (min_le_left _ _).trans (le_abs_self _)

theorem trim_drift {g : Posn Ground} (hg : small omegaK b g) (hf : FiniteVec T f) :
    rootNorm T (shift T g (trim T b K f) - trim T b K f) ≤
      rootNorm T (shift T g f - f) + (K:ℝ)⁻¹ * rootNorm T f :=
  (rootNorm_min_one_sub_le T ((hf.mul_right _).shift g) (hf.mul_right _)).trans
    (weighted_shift T hg K hf)

#print axioms trim_drift
end ConcreteF.Windows.Observe
