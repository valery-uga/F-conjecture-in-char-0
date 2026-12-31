import ObserveCross

/-! The empirical second moment in Note P, allowing arbitrary finite laws. -/
open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 650000
variable {k : Type*} [Field k] {T : Table k} {I A : Type*} [Fintype I] [Fintype A]
    {w : I → ℝ} {q : A → ℝ} {e d : ℝ}
    {V : A → I → T.Point → ℝ} {Y : I → T.Point → ℝ}

theorem deviation (hw : ∀ i, 0 ≤ w i) (hq : IsLaw q) (small : ∀ i, q i ≤ d)
    (hd : 0 ≤ d) (he : 0 ≤ e) (one : e ≤ 1)
    (hv : ∀ a i, FiniteVec T (V a i)) (hy : ∀ i, FiniteVec T (Y i))
    (unit : ∀ a, familySq T w (V a) ≤ 1)
    (corr : ∀ a b, a ≠ b → familyPair T w (V a) (V b) ≤ familySq T w Y + 16*e)
    (near : ∀ a, familySq T w Y - 4*e ≤ familyPair T w (V a) Y)
    {Z P : I → T.Point → ℝ} (hz : ∀ i, FiniteVec T (Z i)) (hp : ∀ i, FiniteVec T (P i))
    (dz : familyNorm T w (Z - familyMix T q V) ≤ e) (dp : familyNorm T w (Y-P) ≤ e) :
    familyNorm T w (Z-P) ≤ Real.sqrt d + 7 * Real.sqrt e := by
  have hm := finiteVec_familyMix T q hv
  have bound := empirical_sq hw hq small he hv hy unit corr near
  have root : familyNorm T w (familyMix T q V - Y) ≤ Real.sqrt d + 5*Real.sqrt e := by
    unfold familyNorm
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,bound.trans ?_⟩
    nlinarith [Real.sq_sqrt hd,Real.sq_sqrt he,
      mul_nonneg (Real.sqrt_nonneg d) (Real.sqrt_nonneg e)]
  have le : e ≤ Real.sqrt e := by
    nlinarith [Real.sq_sqrt he,Real.sqrt_nonneg e]
  have a := familyNorm_triangle T w hw hz hm hp
  have b := familyNorm_triangle T w hw hm hy hp
  linarith only [a,b,le,dz,dp,root]

#print axioms deviation
end ConcreteF.Windows.Observe
