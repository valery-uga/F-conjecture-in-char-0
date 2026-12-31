import ObserveLazy

/-! A half-step of an average controls the mean squared displacement. -/
open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.TriEnergy.Spectral
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 700000
variable {k G A : Type*} [Field k] [CommGroup G] [Fintype A] {T : Table k}
    (D : G →* Posn k) {q : A → ℝ} {f : T.Point → ℝ}

theorem half_mono (hq : IsLaw q) (x : A → G) (hf : FiniteVec T f) :
    variation T D q x (applyOp T D (half q x) f) ≤ variation T D q x f := by
  apply wgt_mono hq.nn
  intro a
  rw [←apply_shift,←map_sub,←rootNorm_sq,←rootNorm_sq]
  exact pow_le_pow_left₀ (rootNorm_nn _ _) (half_norm D hq x ((hf.shift _).sub hf)) _

theorem power_drop (hq : IsLaw q) (x : A → G) (hf : FiniteVec T f) (n : ℕ) :
    (n+1:ℝ) * variation T D q x (applyOp T D (half q x ^ n) f) +
      4*sqNorm T (applyOp T D (half q x ^ (n+1)) f) ≤ 4*sqNorm T f := by
  induction n with
  | zero =>
    simp only [pow_zero,zero_add,pow_one,apply_one,Nat.cast_zero]
    linarith only [half_drop D hq x hf]
  | succ n ih =>
    have old := half_mono D hq x (apply_finite T D (half q x ^ n) hf)
    rw [←apply_mul,←pow_succ'] at old
    have move := half_drop D hq x (apply_finite T D (half q x ^ (n+1)) hf)
    rw [←apply_mul,←pow_succ'] at move
    rw [Nat.cast_succ]
    linarith only [ih,move,mul_le_mul_of_nonneg_left old (by positivity : (0:ℝ) ≤ n+1)]

theorem power_error (hq : IsLaw q) (x : A → G) (hf : FiniteVec T f) (n : ℕ) :
    variation T D q x (applyOp T D (half q x ^ n) f) ≤ 4/(n+1:ℝ) * sqNorm T f := by
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  have h := power_drop D hq x hf n
  linarith only [h,sqNorm_nn T (applyOp T D (half q x ^ (n+1)) f)]

#print axioms power_error
end ConcreteF.Windows.Observe
