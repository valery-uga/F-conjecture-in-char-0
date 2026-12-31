import ObliqueStar

/-!
# One scalar contracting the supporting-line translations

All exceptional row tests use the same scalar. Its choice depends on
the precision, the window and the frame size. The witness and the
group action that scales these translations may be supplied later.
-/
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

def supportDir (Q : Scales) (p : Q.Draw) (j : TripleIndex) :=
  label Q p j.val.2.2 - label Q p j.val.2.1

def oneScalar (T : Table Ground) (F : T.Active → Prop) (d : RatFunc Ground)
    (r : Groundˣ) (s : ℕ) (δ : ℝ) :=
  ∀ D : Groundˣ → Posn Ground, Signed.Scales (Row.motion d) D →
    ∀ f : T.Point → ℝ, UnitVector T f →
    rootNorm T (shift T (D r) f-f) ≤ (drift (frameSize s))^2 →
    mass T.wt (fun i => F i ∧ (s:ℝ)⁻¹ ≤ f (row T T.core i)) ≤ δ

theorem contract_marks (core : Core T) (big : primeP ≤ s) (hd : (s:ℝ)⁻¹ ≤ δ) (hd1 : δ ≤ 1)
    (ac : E (frameSize s) ≤ c)
    (width : (E c:ℝ)⁻¹ ≤ v) (lim : frameSize s ≤ actionDepth) (dep : Q.d+5+4 ≤ s)
    (hg : UnitVector T g)
    (dg : Across T g (Row.motion (supportDir Q p j)) (sites c) v (H 2 ExplicitCurve.identity (E c))
      (drift (frameSize s))) :
    ∃ r : Groundˣ, RatFunc.C r.val ∈ opSet omegaK (probeDepth c) ∧ window (sites c) 1 r.val ∧
      ∀ l : Oblique.Index, oneScalar T (fun i => Oblique.anchor (vertices Q p) j (T.colors i) l ∧
        (s:ℝ)⁻¹ ≤ g (row T T.core i)) (supportDir Q p j) r s (δ/10^6) := by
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
  obtain ⟨r,mr,mw,hit⟩ := contracting big xc jc width
  refine ⟨r,mr,mw,?_⟩
  intro l D sc f hf df
  have star := Oblique.exclude (V := vertices Q p) (t := j) core big dep lim (Q.good p j)
    (Q.global_short p) (loss_bounds ps one (ps.trans_le hd) hd1)
    (loss_inverse big le_rfl hd) l
  have combined := contracted sc vp rate.1.pos rate.2.1 rate.2.2.1
    pos side.2 hδ hl many clip star scale hf hg mr mw hit df
    (dg.weaken (Finset.Subset.refl _) le_rfl (probe_cost hc jc) le_rfl)
  exact (mass_mono T.wt_nn (fun _ h =>
    ⟨h.1.1,small.trans h.2,small.trans h.1.2⟩)).trans combined

theorem contract_odd (core : Core T) (big : primeP ≤ s) (hd : (s:ℝ)⁻¹ ≤ δ) (hd1 : δ ≤ 1)
    (ac : E (frameSize s) ≤ c)
    (width : (E c:ℝ)⁻¹ ≤ v) (lim : frameSize s ≤ actionDepth) (dep : Q.d+5+4 ≤ s)
    (hg : UnitVector T g)
    (dg : Across T g (Row.motion (supportDir Q p j)) (sites c) v (H 2 ExplicitCurve.identity (E c))
      (drift (frameSize s))) {F : T.Active → Prop} {n : ℕ}
    (spec : ∀ i, F i → Q.odd T p i ∧ triangle Q T p j i ∧ Q.confined T n p j i ∧
      (s:ℝ)⁻¹ ≤ g (row T T.core i)) :
    ∃ r : Groundˣ, RatFunc.C r.val ∈ opSet omegaK (probeDepth c) ∧ window (sites c) 1 r.val ∧
      oneScalar T F (supportDir Q p j) r s δ := by
  obtain ⟨r,mr,mw,h⟩ := contract_marks core big hd hd1 ac width lim dep hg dg
  refine ⟨r,mr,mw,?_⟩
  intro D sc f hf df
  let A := fun (l : Oblique.Index) i =>
    (Oblique.anchor (vertices Q p) j (T.colors i) l ∧ (s:ℝ)⁻¹ ≤ g (row T T.core i)) ∧
      (s:ℝ)⁻¹ ≤ f (row T T.core i)
  refine (ConcreteF.Pencil.mass_pos T.wt_nn ?_).trans ((mass_exists_le _ T.wt_nn A).trans ?_)
  · rintro i pos ⟨hit,high⟩
    obtain ⟨odd,tri,side,level⟩ := spec i hit
    obtain ⟨l,hl⟩ := Oblique.anchors Q core pos odd tri side
    exact ⟨l,⟨hl,level⟩,high⟩
  refine (Finset.sum_le_sum (fun l _ => h l D sc f hf df)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have card : Fintype.card Oblique.Index ≤ 10^6 := by
    have q := Blocks.paint_card_le
    simp only [Oblique.Index,Rooted.Hesse,Fintype.card_prod,Fintype.card_fin]
    omega
  have pos := (inv_pos.mpr (budget_pos big)).trans_le hd
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast card : (Fintype.card Oblique.Index:ℝ) ≤ 10^6)
    (show 0 ≤ δ/10^6 by positivity)).trans_eq (by ring)

#print axioms contract_odd
end ConcreteF.Windows.Invariant
