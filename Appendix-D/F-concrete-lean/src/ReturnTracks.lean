import ReturnConflict
open scoped Classical NumberField
open NumberField RationalSections RationalSections.Localization RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.Physical ConcreteF.TriEnergy ConcreteF.Motions
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.TriEnergy.Positive (Family conflict)
open ConcreteF.TriEnergy.Signed (atCore)
open ConcreteF.LinearChild (loss pos top)
open ExplicitCurve (H E P Size)
open RatFunc (C X)
noncomputable section
namespace ConcreteF.Windows.Regular
set_option maxHeartbeats 1000000
set_option maxRecDepth 4700
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
open ConcreteF.TriEnergy.Residual.FixedField (frameSize star_paid)
variable {T : Table Ground} {p r s : ℕ} {f g : ↥(sites s) → T.Point → ℝ}

open ConcreteF.Windows.Observe

theorem tracks_transfer {B : ↥(sites s) → T.Active → Prop} {A : T.Active → Prop}
    {τ μ α β : ℝ} {z : RatFunc Ground}
    (core : Core T) (big : primeP ≤ p) (low : jump 1000 p ≤ r)
    (room : r ≤ actionDepth) (sr : s ≤ r)
    (nz : z ≠ 0) (lin : isSection z) (dir : z ∈ opSet omegaK (jump 200 p))
    (hf : placed T z s (E (E r)) r (initialRate p) f)
    (hg : placed T z s (E (E r)) r (initialRate p) g)
    (sub : ∀ v i, B v i → A i) (cert : ∀ i, A i → Cert (plane p) (T.colors i))
    (l : highLevel p ≤ τ) (m : τ ≤ μ)
    (track : Tracks T B f τ α)
    (cov : mass T.wt (emptyAt T A g μ) ≤ β) :
    Tracks T B g τ (α+β+loss p) := by
  have charge := direction_conflict core big low room sr nz lin dir hf hg
  refine (mass_mono T.wt_nn ?_).trans (mass_or T.wt_nn (mass_or T.wt_nn track cov) charge)
  rintro i ⟨v,on,no⟩
  have a := sub v i on
  rcases lt_or_ge (atCore T (f v) i) τ with bad|seen
  · exact Or.inl (Or.inl ⟨v,on,bad⟩)
  by_cases yes : ∃ w, μ ≤ atCore T (g w) i
  · obtain ⟨w,hw⟩ := yes
    exact Or.inr ⟨cert i a,v,w,fun e => no.not_ge (e.symm ▸ m.trans hw),
      l.trans seen,l.trans (m.trans hw)⟩
  exact Or.inl (Or.inr ⟨a,yes⟩)

#print axioms tracks_transfer
end ConcreteF.Windows.Regular
