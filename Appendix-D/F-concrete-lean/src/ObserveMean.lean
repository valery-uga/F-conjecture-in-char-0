import ObserveWeight

/-! Note P, weighted observations. Keep the factor ‖f‖ in every error
so summing over places does not cost the number of places. -/
open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 600000
variable {k : Type*} [Field k] {T : Table k} {f W X : T.Point → ℝ} {e u : ℝ}
variable {A : Type*} [Fintype A] {q : A → ℝ}

theorem mean (hf : FiniteVec T f) (hw : ∀ i, |W i| ≤ 1) (hx : ∀ i, |X i| ≤ 1)
    (hq : IsLaw q) (s : A → Posn k)
    (ds : ∀ a, rootNorm T (shift T (s a) f - f) ≤ e)
    (ws : ∀ a, rootNorm T (f * (shift T (s a) W - W)) ≤ u) :
    |read T f W (avgShift T q s X) - read T f W X| ≤ rootNorm T f * (u+2*e) := by
  have eq : f * avgShift T q s X = mix T q (fun a => f * shift T (s a) X) := by
    funext i
    simp only [Pi.mul_apply,avgShift,mix,wgt,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have h := fun a => abs_le.mp (moved hf hw hx (s a) (ds a) (ws a))
  let B := rootNorm T f * (u+2*e)
  let R := read T f W X
  have lo (a) : R-B ≤ read T f W (shift T (s a) X) := by
    unfold R B
    linarith only [(h a).1]
  have hi (a) : read T f W (shift T (s a) X) ≤ R+B := by
    unfold R B
    linarith only [(h a).2]
  have l := (hq.const (R-B)).symm.trans_le (wgt_mono hq.nn lo)
  have r := (wgt_mono hq.nn hi).trans_eq (hq.const (R+B))
  have value : read T f W (avgShift T q s X) = wgt q (fun a => read T f W (shift T (s a) X)) := by
    unfold read
    rw [eq,pair_mix_right T _ _ (fun a => hf.mul_right (shift T (s a) X))]
  rw [value,abs_le]
  change -B ≤ _ - R ∧ _ - R ≤ B
  constructor <;> linarith only [l,r]

theorem compare (hf : FiniteVec T f) (hw : ∀ i, |W i| ≤ 1) (hx : ∀ i, |X i| ≤ 1)
    (hq : IsLaw q) (s : A → Posn k)
    (ds : ∀ a, rootNorm T (shift T (s a) f - f) ≤ e)
    (ws : ∀ a, rootNorm T (f * (shift T (s a) W - W)) ≤ u)
    (g : Posn k) (dg : rootNorm T (shift T g f - f) ≤ e)
    (dw : rootNorm T (f * (shift T g W - W)) ≤ u) :
    |read T f W (shift T g X) - read T f W (avgShift T q s X)| ≤ 2*rootNorm T f * (u+2*e) := by
  have h := mean hf hw hx hq s ds ws
  rw [abs_sub_comm] at h
  refine (abs_sub_le _ (read T f W X) _).trans ((add_le_add (moved hf hw hx g dg dw) h).trans_eq ?_)
  ring

#print axioms compare
end ConcreteF.Windows.Observe
