import TailScalarJoin

/-! Continuation version of TagMatchRows. Only the depth of subsequent requests depends on the tail. -/
open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.Physical ConcreteF.TriEnergy ConcreteF.Motions
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.TriEnergy.Positive (Family conflict)
open ConcreteF.TriEnergy.Signed (atCore moveConst)
open ConcreteF.SecondChart (Good sec)
open ConcreteF.TwoCenter (dilation)
open ConcreteF.LinearChild (loss pos top)
open ExplicitCurve (E)
noncomputable section
namespace ConcreteF.Windows.Regular
set_option maxHeartbeats 900000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
open ConcreteF.Windows
variable (K : ExplicitCurve.Size)
variable {T : Table Ground} {p s r t j : ℕ} {x y z : Pt Ground} {τ δ ε η : ℝ}
    {f g w : ↥(sites s) → T.Point → ℝ} {B : T.Active → Prop}

theorem scalar_result_tail (h : Good x y z) (j : ℕ) (big : primeP ≤ t) (late : E t ≤ r)
    (ht : loss t ≤ τ) (ht1 : τ ≤ 1) (hd : loss t ≤ δ) (hd1 : δ ≤ 1) (he : loss t ≤ η)
    (hf : Family T f (scalarsAt (parentRow y z) s r (rise K (j+5) r)) (loss (E t)))
    (hg : Family T g (scalarsAt (childRow h) s r (rise K (j+5) r)) (loss (E t)))
    (covered : mass T.wt (commonHigh T B f g τ) ≤ 40*δ) :
    ∃ v : ↥(sites s) → T.Point → ℝ,
      Family T v (fun i => scalarsAt (dilation (sec y)) s (E (E r)) (rise K j (E (E r))) i ∪
        scalarsAt (parentRow y z) s (E (E r)) (rise K j (E (E r))) i) (2*η) ∧
      mass T.wt (emptyAt T B v (Signed.beta τ δ)) ≤ 41*δ := by
  obtain ⟨v,fam,losses⟩ := join_rows_tail K h j big late ht ht1 hd hd1 he hf hg
  have bad := (mass_exists_le T.wt T.wt_nn (fun i => clipEvent T (f i) (g i) (v i) τ
    (Signed.clipSize τ δ))).trans losses
  have dp := (pos big).trans_le hd
  refine ⟨v,fam,(mass_mono T.wt_nn ?_).trans
    ((mass_or T.wt_nn covered bad).trans (by linarith only [dp]))⟩
  rintro i ⟨on,no⟩
  by_cases e : ∃ l, τ ≤ atCore T (f l) i ∧ τ ≤ atCore T (g l) i
  · obtain ⟨l,a,b⟩ := e
    exact .inr ⟨l,a,b,lt_of_not_ge (fun z => no ⟨l,z⟩)⟩
  exact .inl ⟨on,e⟩


#print axioms scalar_result_tail
end ConcreteF.Windows.Regular
