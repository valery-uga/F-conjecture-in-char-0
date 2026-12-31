import ObserveMean

/-! Note P, weighted observations. Keep the factor ‖f‖ in every error
so summing over places does not cost the number of places. -/
open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 600000
variable {k : Type*} [Field k] {T : Table k} {f W X : T.Point → ℝ} {e u : ℝ}
variable {I : Type*} [Fintype I] {L : ℝ}

def Lip (L : ℝ) (w : (I → ℝ) → ℝ) :=
  ∀ x y, |w x - w y| ≤ L * ∑ i, |x i - y i|

def weight (w : (I → ℝ) → ℝ) (p : I → T.Point → ℝ) (x : T.Point) :=
  w (fun i => p i x)

theorem weight_change (hf : FiniteVec T f) (hl : 0 ≤ L)
    {w : (I → ℝ) → ℝ} (hw : Lip L w) {p : I → T.Point → ℝ}
    (g : Posn k) (hp : ∀ i, rootNorm T (f * (shift T g (p i) - p i)) ≤ e) :
    rootNorm T (f * (shift T g (weight (T:=T) w p) - weight (T:=T) w p)) ≤
      L * (Fintype.card I * e) := by
  let v := fun i => |f * (shift T g (p i) - p i)|
  have hv (i) : FiniteVec T (v i) := (hf.mul_right _).abs
  refine (rootNorm_mono T (hf.mul_right _) ((finiteVec_sum T Finset.univ hv).smul L) ?_).trans ?_
  · intro x
    rw [Pi.mul_apply,abs_mul,Pi.smul_apply,smul_eq_mul,Finset.sum_apply]
    have d := mul_le_mul_of_nonneg_left
      (hw (fun i => shift T g (p i) x) (fun i => p i x)) (abs_nonneg (f x))
    refine d.trans (le_trans ?_ (le_abs_self _))
    rw [mul_left_comm,Finset.mul_sum]
    exact le_of_eq (congrArg (fun y => L*y) (Finset.sum_congr rfl (fun i _ =>
      (abs_mul (f x) (shift T g (p i) x - p i x)).symm)))
  rw [rootNorm_smul,abs_of_nonneg hl]
  refine mul_le_mul_of_nonneg_left ((rootNorm_sum_le T _ hv).trans ?_) hl
  rw [← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const]
  exact Finset.sum_le_sum fun i _ => (rootNorm_abs T _).trans_le (hp i)

#print axioms weight_change
end ConcreteF.Windows.Observe
