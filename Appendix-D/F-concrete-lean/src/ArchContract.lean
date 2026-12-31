import ArchScalar
open scoped Classical
open ExplicitCurve RationalSections RationalSections.LabelHeight
open ConcreteF.CRT ConcreteF.CRT.Lattice ConcreteF.Final ConcreteF.Physical
open ConcreteF.TriEnergy ConcreteF.TriEnergy.Signed
open ConcreteF.TriEnergy.Residual.FixedField
open ConcreteF.JointWindow (UnitVector Across)
open ConcreteF.BranchGeometry
noncomputable section
namespace ConcreteF.Windows.Invariant
set_option maxHeartbeats 1450000
set_option maxRecDepth 4900
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

variable {s c : ℕ} {δ v : ℝ} {T : Table Ground} {g : T.Point → ℝ}
    {Q : Scales} {p : Q.Draw} {j : TripleIndex}

theorem contract_arch (ν : NumberField.InfinitePlace Ground) (core : Core T) (big : primeP ≤ s) (hd : (s:ℝ)⁻¹ ≤ δ) (hd1 : δ ≤ 1)
    {h : RatFunc Ground} (nz : h ≠ 0) (lin : isSection h) (sh : h ∈ opSet omegaK s)
    (ac : E (frameSize s) ≤ c)
    (width : (E c:ℝ)⁻¹ ≤ v) (lim : frameSize s ≤ actionDepth) {u : ℕ} (dep : u+2 ≤ s)
    (hg : UnitVector T g)
    (dg : Across T g (Row.motion h) {Sum.inl ν} v (H 2 ExplicitCurve.identity (E c))
      (drift (frameSize s))) :
    ∃ r : Groundˣ, r.val = (samplerDenom c s (steps (frameSize s)):Ground)⁻¹ ∧
      oneScalar T (fun i => Cert (plane u) (T.colors i) ∧
        (s:ℝ)⁻¹ ≤ g (row T T.core i)) h r s (δ/10^6) := by
  have hi := frame_big big
  have xc := (E.grows _).trans ac
  have hc := hi.trans xc
  have rate := payment hi
  have ps := inv_pos.mpr (budget_pos big)
  have one : (s:ℝ)⁻¹ ≤ 1 := hd.trans hd1
  have vp := (inv_pos.mpr (budget_pos (hc.trans (E.grows c)))).trans_le width
  obtain ⟨pos,small,scale,clip⟩ := input_pay big hd hd1
  have side := level_bounds ps one (ps.trans_le hd) hd1
  have hδ : 0 < δ/10^6 := div_pos (ps.trans_le hd) (by norm_num)
  obtain ⟨hl,many⟩ := separationL_bounds pos side.2 hδ (by linarith only [hd1])
  have jc := (drift_low hi).2.trans ac
  obtain ⟨r,rq,mr,mw,hit⟩ := arch_contracting ν big xc jc width
  refine ⟨r,rq,?_⟩
  intro D sc f hf df
  have high := (((by decide : 100 ≤ 10^6).trans (million big)).trans (star_ge s))
  have star : TranslationExclusion T (fun i => Cert (plane u) (T.colors i))
      ((starScalars s).image (Row.motion h)) (exclusionLoss (s:ℝ)⁻¹ δ) (starRate s) := by
    refine Row.regular_linear T (loss_bounds ps one (ps.trans_le hd) hd1)
      high (loss_inverse big le_rfl hd) nz lin (opSet_mono _ (star_ge _) sh)
      ((plane_depth u).trans (opSet_mono _ (dep.trans (star_ge s)))) ?_
      core.tests core.expand lim _ (fun _ h => h)
    intro z hz
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hz
    exact ⟨q.1,q.2,rfl⟩
  have combined := contracted sc vp rate.1.pos rate.2.1 rate.2.2.1
    pos side.2 hδ hl many clip star scale hf hg mr mw hit df
    (dg.weaken (Finset.Subset.refl _) le_rfl (probe_cost hc jc) le_rfl)
  exact (mass_mono T.wt_nn (fun _ h =>
    ⟨h.1.1,small.trans h.2,small.trans h.1.2⟩)).trans combined

#print axioms contract_arch
end ConcreteF.Windows.Invariant
