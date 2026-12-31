import ObserveResidual

/-! A half-step of an average controls the mean squared displacement. -/
open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.TriEnergy.Spectral
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 700000
variable {k G A : Type*} [Field k] [CommGroup G] [Fintype A] {T : Table k}
    (D : G →* Posn k) {q : A → ℝ} {f : T.Point → ℝ}
variable {Y : T.Point → ℝ} {e : ℝ}

theorem adjoint_drift (hq : IsLaw q) (x : A → G) (hy : FiniteVec T Y)
    (dr : ∀ a b, rootNorm T (shift T (D ((x a)⁻¹*x b)) Y - Y) ≤ e) :
    rootNorm T (applyOp T D (R q x) Y - Y) ≤ e := by
  rw [R,apply_mul,apply_P,←mix_sub_const T hq]
  refine (rootNorm_mix_le T hq (fun a => ((apply_finite T D (P q x) hy).shift _).sub hy)).trans
    (hq.le fun a => ?_)
  rw [←apply_shift,apply_P,←mix_sub_const T hq]
  refine (rootNorm_mix_le T hq (fun b => ((hy.shift _).shift _).sub hy)).trans (hq.le fun b => ?_)
  rw [←shift_mul,←map_mul,mul_comm]
  exact dr a b

theorem mean_pair (hq : IsLaw q) (x : A → G) (hf : FiniteVec T f) (hy : FiniteVec T Y)
    (eq : Y = applyOp T D (P q x) f)
    (dr : ∀ a, rootNorm T (shift T (D (x a)) Y - Y) ≤ e) :
    pair T Y (f-Y) ≤ rootNorm T f * e := by
  rw [pair_sub_right T _ hf hy,pair_comm T Y f]
  have l : pair T Y Y = wgt q (fun a => pair T (shift T (D (x a)) f) Y) := by
    conv_lhs => lhs; rw [eq,apply_P]
    rw [pair_mix_left T q (fun a => hf.shift _)]
  have b := (hq.const (pair T f Y - rootNorm T f * e)).symm.trans_le (wgt_mono hq.nn
    (fun a => (show pair T f Y - rootNorm T f * e ≤ pair T (shift T (D (x a)) f) Y by
      linarith only [(abs_le.mp (cross_error hf hy _ (dr a))).1])))
  linarith only [l,b]

theorem energy (hq : IsLaw q) (x : A → G) (hf : FiniteVec T f) (hy : FiniteVec T Y)
    (he : 0 ≤ e) (size : rootNorm T Y ≤ rootNorm T f)
    (near : pair T Y (f-Y) ≤ rootNorm T f * (2*e))
    (dr : rootNorm T (applyOp T D (R q x) Y - Y) ≤ 2*e) :
    sqNorm T (applyOp T D (P q x) f) ≤ sqNorm T (applyOp T D (P q x) (f-Y)) +
      sqNorm T Y + 12*(rootNorm T f * e) := by
  have hd := hf.sub hy
  have bd := (rootNorm_sub_le T hf hy).trans (add_le_add le_rfl size)
  have c := (pair_le T ((apply_finite T D (R q x) hy).sub hy) hd).trans
    (mul_le_mul dr bd (rootNorm_nn _ _) (by positivity))
  rw [pair_sub_left T (apply_finite T D _ hy) hy,pair_R T D _ _ hy hd] at c
  have h := sqNorm_add T (apply_finite T D (P q x) hy) (apply_finite T D (P q x) hd)
  rw [← map_add,add_sub_cancel] at h
  linarith only [h,(abs_le.mp c).2,near,sqNorm_P T D hq x hy]

#print axioms energy
end ConcreteF.Windows.Observe
