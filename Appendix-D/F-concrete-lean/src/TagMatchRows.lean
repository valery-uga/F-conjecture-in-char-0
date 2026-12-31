import TagLineConflict

/-! On the common event, the auxiliary two-direction family identifies
the parent and child places before the two dilations are joined. -/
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
variable {T : Table Ground} {p s r t j : ℕ} {x y z : Pt Ground} {τ δ ε η : ℝ}
    {f g w : ↥(sites s) → T.Point → ℝ} {B : T.Active → Prop}

def commonHigh (T : Table Ground) (B : T.Active → Prop) (f g : ↥(sites s) → T.Point → ℝ)
    (τ : ℝ) (i : T.Active) :=
  B i ∧ ¬∃ v, τ ≤ atCore T (f v) i ∧ τ ≤ atCore T (g v) i

theorem common_high (sub : ∀ i, B i → Cert (plane p) (T.colors i))
    (cf : mass T.wt (emptyAt T B f τ) ≤ 7*δ)
    (cg : mass T.wt (emptyAt T B g τ) ≤ 7*δ)
    (cw : mass T.wt (emptyAt T B w τ) ≤ 24*δ)
    (lo : ε ≤ τ)
    (c1 : mass T.wt (conflict T (fun i => Cert (plane p) (T.colors i)) f w ε) ≤ δ)
    (c2 : mass T.wt (conflict T (fun i => Cert (plane p) (T.colors i)) w g ε) ≤ δ) :
    mass T.wt (commonHigh T B f g τ) ≤ 40*δ := by
  have h := mass_or T.wt_nn (mass_or T.wt_nn cf cg)
    (mass_or T.wt_nn cw (mass_or T.wt_nn c1 c2))
  refine (mass_mono T.wt_nn ?_).trans (h.trans_eq (by ring))
  rintro i ⟨on,no⟩
  by_cases a : ∃ v, τ ≤ atCore T (f v) i
  · by_cases b : ∃ v, τ ≤ atCore T (g v) i
    · by_cases c : ∃ v, τ ≤ atCore T (w v) i
      · obtain ⟨v,hv⟩ := a
        obtain ⟨u,hu⟩ := b
        obtain ⟨l,hl⟩ := c
        by_cases e : v = l
        · subst v
          exact .inr (.inr (.inr ⟨sub i on,l,u,fun eq => no ⟨u,eq ▸ hv,hu⟩,lo.trans hl,lo.trans hu⟩))
        exact .inr (.inr (.inl ⟨sub i on,v,l,e,lo.trans hv,lo.trans hl⟩))
      exact .inr (.inl ⟨on,c⟩)
    exact .inl (.inr ⟨on,b⟩)
  exact .inl (.inl ⟨on,a⟩)

theorem scalar_result (h : Good x y z) (j : ℕ) (big : primeP ≤ t) (late : E t ≤ r)
    (ht : loss t ≤ τ) (ht1 : τ ≤ 1) (hd : loss t ≤ δ) (hd1 : δ ≤ 1) (he : loss t ≤ η)
    (hf : Family T f (scalarsAt (parentRow y z) s r (jump (j+5) r)) (loss (E t)))
    (hg : Family T g (scalarsAt (childRow h) s r (jump (j+5) r)) (loss (E t)))
    (covered : mass T.wt (commonHigh T B f g τ) ≤ 40*δ) :
    ∃ v : ↥(sites s) → T.Point → ℝ,
      Family T v (fun i => scalarsAt (dilation (sec y)) s (E (E r)) (jump j (E (E r))) i ∪
        scalarsAt (parentRow y z) s (E (E r)) (jump j (E (E r))) i) (2*η) ∧
      mass T.wt (emptyAt T B v (Signed.beta τ δ)) ≤ 41*δ := by
  obtain ⟨v,fam,losses⟩ := join_rows h j big late ht ht1 hd hd1 he hf hg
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

#print axioms scalar_result
end ConcreteF.Windows.Regular
