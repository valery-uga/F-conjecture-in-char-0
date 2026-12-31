import ResidualChart

/-!
# Additive drift fixed before choosing the final place window

The parameter x bounds the regular certificate and fixes the precision
of translation exclusion. A second parameter z can then be made large
enough for the window returned by a previous additive construction.
Only the frame and the chart depth use this larger parameter. The
additive witness keeps its original motion tolerance throughout.
-/
open scoped Classical NumberField
open NumberField RationalSections ExplicitCurve
open RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.CRT ConcreteF.CRT.Lattice
open ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy.Tree ConcreteF.TriEnergy.Signed
noncomputable section
namespace ConcreteF.TriEnergy.Residual.FixedField
set_option exponentiation.threshold 2048
set_option maxRecDepth 5400
set_option maxHeartbeats 1500000
attribute [local irreducible] ConcreteF.dimD ConcreteF.primeP

variable {T : Table Ground} {K : Size} {x z d : ℕ} {α τ δ η : ℝ}
    {F : T.Active → Prop} {g : T.Point → ℝ} {B : Finset (RatFunc Ground)}

theorem frameSize_mono (xz : x ≤ z) : frameSize x ≤ frameSize z :=
  E.mono (E.mono (E.mono (Nat.pow_le_pow_left (Nat.pow_le_pow_left xz 6) 14)))

theorem regular_singletons_early (a : RegularFrame T K z α) (big : primeP ≤ x) (xz : x ≤ z)
    (st : (x:ℝ)⁻¹ ≤ τ) (ht1 : τ ≤ 1) (sd : (x:ℝ)⁻¹ ≤ δ) (hd1 : δ ≤ 1)
    (sη : (x:ℝ)⁻¹ ≤ η)
    (labels : B ⊆ opSet omegaK x) (linear : ∀ y ∈ B, isSection y)
    (test : T.tests omegaK d)
    (ex : d*(T.expand omegaK d).card ≤ (d+1)*T.core.card)
    (lim : H 2 K z ≤ d) (sub : ∀ i, F i → Physical.Cert B (T.colors i))
    (fg : FiniteVec T g) (ng : 0 ≤ g) (bg : rootNorm T g ≤ 1)
    (dg : Moves T g (additiveTests a) (2*workError τ δ (starRate x) η)) :
    LocalWitness a d F g τ δ η := by
  let N := roundsAt τ δ (starRate x) η
  let h := fun _ : ℕ => K a.b
  have large := big.trans xz
  let L := a.layer (input_big large) h N
  have xb := (E.grows a.x).trans a.window
  have base := a.large.trans xb
  have fromSmall := (frameSize_mono xz).trans (E.grows _)
  have paid := fromSmall.trans base
  have hx := (input_big large).trans a.large
  have high := million (hx.trans xb)
  have rate := inv_anti₀ (budget_pos (frame_big big)) (Nat.cast_le.mpr paid)
  have t := rate.trans (reciprocal_frame big)
  have steps : N ≤ a.b^103 := stages_le_pow high (t.trans st) (t.trans sd)
    (rate.trans (star_precision big)) (t.trans sη)
  have cost : Charges K a.b N h := fun i _ =>
    ⟨(hx.trans xb).trans (K.grows _),K.mono (final_big _ _ _)⟩
  have depth : L.atDepth 0 ≤ H 0 K a.b :=
    planned_bound high ((sites_card hx).trans a.window) (cutDenom_pos hx) (sites a.b)
      steps cost
  have win : L.denom 0 = cutDenom a.x := by
    change cutDenom a.x * _ ^ (0:ℕ) = _
    rw [pow_zero,mul_one]
  have drift : Moves T g (L.support moveConst 0) (2*workError τ δ (starRate x) η) := by
    intro w hw
    apply dg w
    obtain ⟨u,hu,near,rfl⟩ := (placeShifts_mem _ _).mp hw
    rw [win] at near
    exact (placeShifts_mem _ _).mpr ⟨u,opSet_mono _ depth hu,
      fun v hv => near v (sites_mono xb hv),rfl⟩
  have bound := end_le_chart a lim large
  have cap := paid.trans (((H 0 K).grows _).trans bound)
  have exc := regular_exclusion big st ht1 sd hd1 labels linear test ex cap sub
  have pos := inv_pos.mpr (budget_pos big)
  have sp := (inv_pos.mpr (budget_pos (frame_big big))).trans_le (star_precision big)
  have later := inv_anti₀ (budget_pos (frame_big big)) (Nat.cast_le.mpr (frameSize_mono xz))
  have inv := later.trans (reciprocal_frame big)
  have precision := later.trans (star_precision big)
  have lower := inv_anti₀ (budget_pos (frame_big large)) (Nat.cast_le.mpr (E.grows (frameSize z)))
  have pr := rate_motion (frame_big large) (inv.trans st) (inv.trans sd)
    precision (inv.trans sη)
  obtain ⟨_,width,result⟩ := a.adaptive (input_big large) (pos.trans_le st) ht1
    (pos.trans_le sd) hd1 sp (pos.trans_le sη)
    (lower.trans (inv.trans st)) (lower.trans (inv.trans sd))
    (lower.trans precision) (lower.trans (inv.trans sη)) cost
    (fun w hw => opSet_mono _ paid (star_small big w hw)) exc fg ng bg drift
    (rate_pos (frame_big large)).le pr
  have last : offerLimit K a.b N ≤ d := by
    have e := (bill high steps K).trans bound
    exact ((E.grows _).trans ((E.grows _).trans ((E.grows _).trans
      ((E.grows _).trans (E.grows _))))).trans e
  intro i
  obtain ⟨j,hj,y,out,pt⟩ := result i
  have endWidth := (width j hj.le).trans
    ((E.mono (stage_incr K a.b hj.le)).trans last)
  refine ⟨y,restrict_motion out ?_,pt⟩
  intro v
  apply Finset.union_subset_union _ (Finset.Subset.refl _)
  exact add_mono _ _ le_rfl (Nat.mul_pos (by decide)
    (Nat.mul_pos (by decide) (L.denom_pos _))) endWidth

/-- The additive drift and all small-label requirements depend on x.
The subsequent frame selection may use any z at least x. -/
theorem regular_chart_early (K : Size) (big : primeP ≤ x) (xz : x ≤ z)
    (ha : (x:ℝ)⁻¹ ≤ α) (ha1 : α ≤ 1)
    (test : T.tests omegaK d) (bd : T.Boundary omegaK d)
    (ex : d*(T.expand omegaK d).card ≤ (d+1)*T.core.card)
    (lim : H 2 K z ≤ d) :
    ∃ a : RegularFrame T K z α,
      ∀ (τ δ η : ℝ), (x:ℝ)⁻¹ ≤ τ → τ ≤ (α^3/2^16)/4 →
      (x:ℝ)⁻¹ ≤ δ → δ ≤ 1 → (x:ℝ)⁻¹ ≤ η →
      ∀ B : Finset (RatFunc Ground), B ⊆ opSet omegaK x →
      (∀ y ∈ B, isSection y) →
      ∀ F : T.Active → Prop, (∀ i, F i → Physical.Cert B (T.colors i)) →
      ∀ g : T.Point → ℝ, FiniteVec T g → 0 ≤ g → rootNorm T g ≤ 1 →
      Moves T g (additiveTests a) (2*workError τ δ (starRate x) η) →
      CoveredLocally a d F g τ δ η := by
  have la := (inv_anti₀ (budget_pos big) (Nat.cast_le.mpr xz)).trans ha
  obtain ⟨a⟩ := regular_frame_at K (big.trans xz) la ha1 test bd ex lim
  refine ⟨a,?_⟩
  intro τ δ η st low sd hd1 sη B labels linear F sub g fg ng bg dg
  have pos := (inv_pos.mpr (budget_pos big)).trans_le ha
  have ht1 : τ ≤ 1 := by linarith only [low,pow_le_one₀ pos.le ha1 (n := 3)]
  exact (regular_singletons_early a big xz st ht1 sd hd1 sη labels linear
    test ex lim sub fg ng bg dg).combine low

#print axioms frameSize_mono
#print axioms regular_singletons_early
#print axioms regular_chart_early
end ConcreteF.TriEnergy.Residual.FixedField
