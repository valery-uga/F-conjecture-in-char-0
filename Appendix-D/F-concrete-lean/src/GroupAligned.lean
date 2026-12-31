import GroupBaseMove

/-! Continuation version of TagMatchData. Only the depth of subsequent requests depends on the tail. -/
open scoped Classical
open RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.Physical ConcreteF.TriEnergy ConcreteF.Motions
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.TriEnergy.Positive (Family conflict singles)
open ConcreteF.TriEnergy.Signed (atCore moveConst)
open ConcreteF.LinearChild (loss pos top)
open ConcreteF.SecondChart (Bdd Good sec)
open ConcreteF.TwoCenter (dilation)
open ExplicitCurve (E P)
noncomputable section
namespace ConcreteF.Windows.Regular
set_option maxHeartbeats 1200000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
open ConcreteF.Windows
variable (K : ExplicitCurve.Size)
variable {T : Table Ground} {p u b r j : ℕ} {η : ℝ}
    {B : T.Active → Prop} {x y z : Pt Ground}
open ConcreteF.Windows.Observe
variable {h : Good x y z} {l : ℕ}
    {f : ↥(sites r) → T.Point → ℝ} {α : ℝ}

theorem as_placed (a : Family T f (singles moveConst (sites r) (E (E r)) r) η) :
    placed T 1 r (E (E r)) r η f := by
  unfold placed
  rwa [show Row.motion (1:RatFunc Ground) = moveConst from by
    funext t; simp [Row.motion,moveConst]]

theorem MatchDataTail.aligned (a : MatchDataTail K T B h u b r j)
    (core : Core T) (big : primeP ≤ p) (le : p ≤ u) (later : jump 1010 u ≤ b)
    (low : b ≤ r) (room : r ≤ actionDepth) (sub : ∀ i, B i → Cert (plane p) (T.colors i))
    (test : Family T f (singles moveConst (sites r) (E (E r)) r) (initialRate (jump 210 u)))
    (cov : mass T.wt (emptyAt T B f (loss (jump 210 u))) ≤ α) :
    Tracks T (a.assigned K) f (loss (jump 210 u)) (α+loss u) := by
  let q := jump 210 u
  have hi := big.trans le
  have uq : u ≤ q := (jump 210).grows _
  have pq := le.trans uq
  have qb : jump 1000 q ≤ b :=
    (jump_comp (by decide : 1000 < 1010) (by decide : 210 < 1010)).trans later
  have small : loss b ≤ initialRate q :=
    WordEst.inv_mono (p100 ((hi.trans uq).trans ((jump 1000).grows _))) qb
  have hb := (hi.trans ((jump 1010).grows u)).trans later
  have bf := ((jump 140).grows b).trans (E.grows _)
  have fee : fineDrift b ≤ loss b := WordEst.inv_mono (p100 hb) bf
  have first := raise_bound (as_placed a.fixed) (pos (hb.trans bf)).le (fee.trans small)
  have second := as_placed test
  have conflict := color_conflict core (hi.trans uq) (qb.trans low) room first second
  have charge := conflict.trans (show loss q ≤ loss u from WordEst.inv_mono (p100 hi) uq)
  have l : highLevel q ≤ loss (jump 210 u) := WordEst.inv_mono (p100 (hi.trans uq)) ((jump 200).grows q)
  have m : loss (jump 210 u) ≤ directionLevel u :=
    WordEst.inv_mono (p100 (hi.trans ((jump 127).grows _))) (jump_order (by decide) _)
  refine (mass_mono T.wt_nn ?_).trans (mass_or T.wt_nn cov charge)
  rintro i ⟨v,⟨on,seen⟩,no⟩
  by_cases yes : ∃ w, loss (jump 210 u) ≤ atCore T (f w) i
  · obtain ⟨w,hw⟩ := yes
    exact Or.inr ⟨(sub i on).mono (plane_mono pq),v,w,fun e => no.not_ge (e.symm ▸ hw),
      l.trans (m.trans seen),l.trans hw⟩
  exact Or.inl ⟨on,yes⟩

#print axioms MatchDataTail.aligned
end ConcreteF.Windows.Regular
