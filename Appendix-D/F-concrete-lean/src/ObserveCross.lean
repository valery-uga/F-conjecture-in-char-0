import ObserveEmpirical

/-! Note P, weighted observations. Keep the factor ‖f‖ in every error
so summing over places does not cost the number of places. -/
open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 600000
variable {k : Type*} [Field k] {T : Table k} {f W X : T.Point → ℝ} {e u : ℝ}

theorem cross_error (hf : FiniteVec T f) (hy : FiniteVec T X) (g : Posn k)
    (dg : rootNorm T (shift T g X - X) ≤ e) :
    |pair T (shift T g f) X - pair T f X| ≤ rootNorm T f * e := by
  rw [pair_shift_left,← pair_sub_right T f (hy.shift _) hy]
  refine (pair_le T hf ((hy.shift _).sub hy)).trans (mul_le_mul_of_nonneg_left ?_ (rootNorm_nn _ _))
  rw [rootNorm_inv_sub]
  exact dg

theorem cross_lower {A : Type*} [Fintype A] {q : A → ℝ} (hq : IsLaw q)
    (s : A → Posn k) (hf : FiniteVec T f)
    (hy : X = avgShift T q s f)
    (ds : ∀ a, rootNorm T (shift T (s a) X - X) ≤ 2*e)
    (g : Posn k) (dg : rootNorm T (shift T g X - X) ≤ 2*e) :
    sqNorm T X - 4 * (rootNorm T f * e) ≤ pair T (shift T g f) X := by
  have fin : FiniteVec T X := hy.symm ▸ finiteVec_avgShift T q s hf
  have hi : sqNorm T X ≤ pair T f X + rootNorm T f * (2*e) := by
    rw [←pair_self]
    conv_lhs => lhs; rw [hy]
    unfold avgShift
    rw [pair_mix_left T q (fun a => hf.shift (s a))]
    exact hq.le fun a => (sub_le_iff_le_add'.mp (abs_le.mp (cross_error hf fin _ (ds a))).2)
  linarith only [hi,(abs_le.mp (cross_error hf fin g dg)).1]

#print axioms cross_lower
end ConcreteF.Windows.Observe
