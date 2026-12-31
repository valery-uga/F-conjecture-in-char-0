import ObservePower

/-! A half-step of an average controls the mean squared displacement. -/
open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.TriEnergy.Spectral
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 700000
variable {k G A : Type*} [Field k] [CommGroup G] [Fintype A] {T : Table k}
    (D : G →* Posn k) {q : A → ℝ} {f : T.Point → ℝ}

theorem shift_add (hf : FiniteVec T f) (a b : G) :
    rootNorm T (shift T (D (a*b)) f - f) ≤
      rootNorm T (shift T (D a) f - f) + rootNorm T (shift T (D b) f - f) := by
  rw [map_mul,shift_mul,add_comm]
  have h := rootNorm_triangle T ((hf.shift (D b)).shift (D a)) (hf.shift (D a)) hf
  rwa [rootNorm_shift_sub] at h

theorem triple_sq (hf : FiniteVec T f) (a b c : G) :
    sqNorm T (shift T (D (a*b*c)) f - f) ≤
      3*(sqNorm T (shift T (D a) f - f) + sqNorm T (shift T (D b) f - f) +
        sqNorm T (shift T (D c) f - f)) := by
  have d := (shift_add D hf (a*b) c).trans (add_le_add (shift_add D hf a b) le_rfl)
  simp only [←rootNorm_sq]
  refine (pow_le_pow_left₀ (rootNorm_nn _ _) d 2).trans ?_
  generalize rootNorm T (shift T (D a) f - f) = x
  generalize rootNorm T (shift T (D b) f - f) = y
  generalize rootNorm T (shift T (D c) f - f) = z
  nlinarith [sq_nonneg (x-y),sq_nonneg (y-z),sq_nonneg (x-z)]

theorem triple_error (hq : IsLaw q) (hf : FiniteVec T f)
    (w x y z : A → G) (split : ∀ a, w a = x a*y a*z a) :
    sqNorm T (applyOp T D (P q w) f - f) ≤
      3*(variation T D q x f + variation T D q y f + variation T D q z f) := by
  rw [apply_P,←mix_sub_const T hq]
  refine (sqNorm_mix_le T hq (fun a => (hf.shift (D (w a))).sub hf)).trans ?_
  unfold variation
  rw [←wgt_add,←wgt_add,←mul_wgt]
  apply wgt_mono hq.nn
  intro a
  rw [split]
  exact triple_sq D hf _ _ _

#print axioms triple_error
end ConcreteF.Windows.Observe
