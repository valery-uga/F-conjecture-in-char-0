import InvariantScaleScalar

/-! # Scaling exclusion on the overlap with the additive witness -/
open scoped Classical
open ExplicitCurve RationalSections RationalSections.LabelHeight
open ConcreteF.CRT ConcreteF.CRT.Lattice ConcreteF.Final ConcreteF.Physical
open ConcreteF.TriEnergy ConcreteF.TriEnergy.Signed
open ConcreteF.TriEnergy.Residual.FixedField
open ConcreteF.JointWindow (UnitVector Across)
noncomputable section
namespace ConcreteF.Windows.Invariant
set_option maxHeartbeats 1400000
set_option maxRecDepth 4800
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

variable {s c d D : ℕ} {δ v : ℝ} {T : Table Ground} {f g : T.Point → ℝ}
   {B : Finset (RatFunc Ground)} {F : T.Active → Prop}

theorem overlap (big : primeP ≤ s) (hd : (s:ℝ)⁻¹ ≤ δ) (hd1 : δ ≤ 1)
    (ac : E (frameSize s) ≤ c)
    (width : (E c:ℝ)⁻¹ ≤ v) (price : H 2 ExplicitCurve.identity (E c) ≤ D)
    (labels : B ⊆ opSet omegaK s) (linear : ∀ y ∈ B, isSection y)
    (test : T.tests omegaK d) (ex : (T.expand omegaK d).card ≤ 2*T.core.card)
    (lim : frameSize s ≤ d) (sub : ∀ i, F i → Cert B (T.colors i))
    (m a : Ground) (hf : UnitVector T f) (hg : UnitVector T g)
    (df : ∀ r : Groundˣ, RatFunc.C r.val ∈ opSet omegaK D →
      rootNorm T (shift T (rowOp m a r) f - f) ≤ (D:ℝ)⁻¹)
    (dg : Across T g moveConst (sites c) v (H 2 ExplicitCurve.identity (E c)) (drift (frameSize s))) :
    mass T.wt (fun i => F i ∧ (s:ℝ)⁻¹ ≤ f (row T T.core i) ∧
      (s:ℝ)⁻¹ ≤ g (row T T.core i)) ≤ δ/10^6 := by
  have hi := frame_big big
  have xc := (E.grows _).trans ac
  have hc := hi.trans xc
  have le := ((E.grows c).trans ((H 2 ExplicitCurve.identity).grows _)).trans price
  have rate := payment hi
  have p := inv_pos.mpr (budget_pos big)
  have one : (s:ℝ)⁻¹ ≤ 1 := hd.trans hd1
  have vp := (inv_pos.mpr (budget_pos (hc.trans (E.grows c)))).trans_le width
  obtain ⟨pos,small,scale,clip⟩ := input_pay big hd hd1
  have side := level_bounds p one (p.trans_le hd) hd1
  have hδ : 0 < δ/10^6 := div_pos (p.trans_le hd) (by norm_num)
  obtain ⟨hl,many⟩ := separationL_bounds pos side.2 hδ (by linarith only [hd1])
  have paid := drift_low hi
  have jc := paid.2.trans ac
  obtain ⟨r,mr,mw,hit⟩ := contracting big xc jc width
  have total := probe_cost hc jc
  have available : probeDepth c ≤ D := (Nat.le_add_right _ _).trans (total.trans price)
  have dr := (df r (opSet_mono _ available mr)).trans
    ((inv_anti₀ (budget_pos (hi.trans (E.grows _))) (Nat.cast_le.mpr (ac.trans le))).trans paid.1)
  have high := (((by decide : 100 ≤ 10^6).trans (million big)).trans (star_ge s))
  have star : TranslationExclusion T F ((starScalars s).image moveConst)
      (exclusionLoss (s:ℝ)⁻¹ δ) (starRate s) :=
    Row.regular_constant T (loss_bounds p one (p.trans_le hd) hd1)
      high (loss_inverse big le_rfl hd) (labels.trans (opSet_mono _ (star_ge s))) linear
      test ex lim F sub
  have combined := contracted (row_motion m a) vp rate.1.pos rate.2.1 rate.2.2.1
    pos side.2 hδ hl many clip star scale hf hg mr mw hit dr
    (dg.weaken (Finset.Subset.refl _) le_rfl total le_rfl)
  exact le_trans (mass_mono T.wt_nn (fun _ h =>
    ⟨h.1,small.trans h.2.1,small.trans h.2.2⟩)) combined

#print axioms overlap
end ConcreteF.Windows.Invariant
