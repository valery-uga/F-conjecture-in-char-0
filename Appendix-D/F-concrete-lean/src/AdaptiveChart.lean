import ResidualEarly

/-!
# Requests after the singleton precision is fixed

At cycle j the additive denominator is at most the stated integer w.
All single-place tests are then available out to K(w). The same w
bounds the norm of each finite prime under consideration. There is
one such choice for each of the two sides.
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


def AdaptiveWitness (a : RegularFrame T K z α) (F : T.Active → Prop)
    (g : T.Point → ℝ) (τ δ η : ℝ) :=
  ∀ i, ∃ w, a.b ≤ w ∧ K w ≤ H 0 K a.b ∧
    ∃ y : ↥(sites a.x) → T.Point → ℝ,
      Signed.Result T F (a.f i) g y
        (targets moveConst (pairAction Ground i) (sites a.x) (cutWindow a.x) (K w) w)
          τ (level τ δ) δ η ∧
      ∀ v p, y v p ≤ 1

theorem flexible (a : RegularFrame T K z α) (big : primeP ≤ x) (xz : x ≤ z)
    (st : (x:ℝ)⁻¹ ≤ τ) (ht1 : τ ≤ 1) (sd : (x:ℝ)⁻¹ ≤ δ) (hd1 : δ ≤ 1)
    (sη : (x:ℝ)⁻¹ ≤ η)
    (labels : B ⊆ opSet omegaK x) (linear : ∀ y ∈ B, isSection y)
    (test : T.tests omegaK d)
    (ex : d*(T.expand omegaK d).card ≤ (d+1)*T.core.card)
    (lim : H 2 K z ≤ d) (sub : ∀ i, F i → Physical.Cert B (T.colors i))
    (fg : FiniteVec T g) (ng : 0 ≤ g) (bg : rootNorm T g ≤ 1)
    (dg : Moves T g (additiveTests a) (2*workError τ δ (starRate x) η)) :
    AdaptiveWitness a F g τ δ η := by
  let N := roundsAt τ δ (starRate x) η
  let h := fun j : ℕ => K (offerLimit K a.b j)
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
    ⟨(hx.trans xb).trans ((final_big _ _ _).trans (K.grows _)),le_rfl⟩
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
  have last : offerLimit K a.b N ≤ H 0 K a.b := by
    have e := bill high steps K
    exact ((E.grows _).trans ((E.grows _).trans ((E.grows _).trans
      ((E.grows _).trans (E.grows _))))).trans e
  intro i
  obtain ⟨j,hj,y,out,pt⟩ := result i
  refine ⟨offerLimit K a.b j,final_big _ _ _,(cost.endBound j hj).2.trans last,
    y,restrict_motion out ?_,pt⟩
  intro v
  apply Finset.union_subset_union _ (Finset.Subset.refl _)
  exact add_mono _ _ le_rfl (Nat.mul_pos (by decide)
    (Nat.mul_pos (by decide) (L.denom_pos _))) (width j hj.le)

#print axioms flexible
end ConcreteF.TriEnergy.Residual.FixedField
