import ObserveSum

/-! The empirical second moment in Note P, allowing arbitrary finite laws. -/
open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 650000
variable {k : Type*} [Field k] {T : Table k} {I A : Type*} [Fintype I] [Fintype A]
    {w : I → ℝ} {q : A → ℝ} {e d : ℝ}
    {V : A → I → T.Point → ℝ} {Y : I → T.Point → ℝ}

theorem diagonal (hq : IsLaw q) (small : ∀ i, q i ≤ d) (a : A)
    {f : A → ℝ} {b : ℝ} (hb : 0 ≤ b) (diag : f a ≤ 1)
    (off : ∀ j, a ≠ j → f j ≤ b) : wgt q f ≤ d + b := by
  let g := fun j => if j = a then (1:ℝ) else 0
  have eq : wgt q g = q a := by simp [wgt,g]
  have bound (j) : f j ≤ g j + b := by
    by_cases h : j = a
    · subst j; simpa [g] using diag.trans (le_add_of_nonneg_right hb)
    simpa [g,h] using off j (Ne.symm h)
  refine (wgt_mono hq.nn bound).trans ?_
  rw [wgt_add,eq,hq.const]
  exact add_le_add (small a) le_rfl

theorem empirical_sq (hw : ∀ i, 0 ≤ w i) (hq : IsLaw q) (small : ∀ i, q i ≤ d)
    (he : 0 ≤ e) (hv : ∀ a i, FiniteVec T (V a i)) (hy : ∀ i, FiniteVec T (Y i))
    (unit : ∀ a, familySq T w (V a) ≤ 1)
    (corr : ∀ a b, a ≠ b → familyPair T w (V a) (V b) ≤ familySq T w Y + 16*e)
    (near : ∀ a, familySq T w Y - 4*e ≤ familyPair T w (V a) Y) :
    familySq T w (familyMix T q V - Y) ≤ d + 24*e := by
  have hm := finiteVec_familyMix T q hv
  have second : familySq T w (familyMix T q V) ≤ d + (familySq T w Y + 16*e) := by
    rw [←familyPair_self,familyPair_mix_left T w q hv]
    refine hq.le fun a => ?_
    rw [familyPair_mix_right T w _ q hv]
    refine diagonal hq small a (add_nonneg (familySq_nonneg T w hw Y) (by positivity)) ?_ (corr a)
    rw [familyPair_self]
    exact unit a
  have cross := (hq.const _).symm.trans_le (wgt_mono hq.nn near)
  rw [familySq_sub T w hm hy,familyPair_mix_left T w q hv]
  linarith only [cross,second]

#print axioms empirical_sq
end ConcreteF.Windows.Observe
