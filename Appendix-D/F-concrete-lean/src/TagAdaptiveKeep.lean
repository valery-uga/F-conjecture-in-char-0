import VecClipBounded
import TagRetainedCut

/-! An adaptive, bounded-depth extension of a family with a commuting
translation direction. The width is given before the continuation tests. -/
open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.Motions ExplicitCurve
open RationalSections.Localization (PrimeOf AllPlaces placeNorm)
open ConcreteF.TriEnergy.Residual.FixedField (Charges)
noncomputable section
namespace ConcreteF.TriEnergy.Positive
open Signed
set_option maxHeartbeats 1300000
set_option maxRecDepth 5500
attribute [local irreducible] ConcreteF.dimD ConcreteF.primeP

variable {act retain : Ground → Posn Ground} {D : Groundˣ → Posn Ground}
  {S U : Places} {t : ℝ} {x a w : ℕ} {T : Table Ground}
  {g : T.Point → ℝ} {f : ↥S → T.Point → ℝ}
  {τ δ η η₀ : ℝ} {F : T.Active → Prop}

theorem adaptive_carry (K : Size) (hx : 10^6 ≤ x) (hp : primeP ≤ x)
    (hs : S.card ≤ x) (ha : 0 < a) (ax : a ≤ x) (sub : S ⊆ U)
    (cap : ∀ v : PrimeOf Ground, Sum.inr v ∈ U → Ideal.absNorm v.asIdeal ≤ P x)
    (pt : (a:ℝ)⁻¹ ≤ t) (scale : Signed.Scales act D)
    (ht : (x:ℝ)⁻¹ ≤ τ) (ht1 : τ ≤ 1) (hd : (x:ℝ)⁻¹ ≤ δ) (hd1 : δ ≤ 1)
    (he : (x:ℝ)⁻¹ ≤ η₀) (hη : (x:ℝ)⁻¹ ≤ η)
    {Z : Finset Ground} (hz : ∀ z ∈ Z, RatFunc.C z ∈ opSet omegaK x)
    (ex : TranslationExclusion T F (Z.image retain) (compareMass τ δ) η₀)
    (inp : Family T f (fun v : ↥S => extMul D {v.val} t (H 0 K x)) (workPrecision τ δ η₀ η))
    (fg : FiniteVec T g) (ng : 0 ≤ g) (bg : rootNorm T g ≤ 1)
    (dg : Moves T g (placeShifts act U (H 0 K x) a) (2*workError τ δ η₀ η))
    (comm : ∀ u v, Commute (retain u) (act v))
    (zero : retain 0 = 1) (add : ∀ u v, retain (u+v) = retain u * retain v)
    (wp : 0 < w) (wx : w ≤ x)
    (keep : Family T f (Positive.singles retain S (H 0 K x) w) (workPrecision τ δ η₀ η)) :
    ∃ b, x ≤ b ∧ K b ≤ H 0 K x ∧ ∃ y : ↥S → T.Point → ℝ,
      Result T F (radial T f (fullCut ↥S)) g y (targets act D S t (K b) b) τ (level τ δ) δ η ∧
      Family T y (Positive.singles retain S (K b) w) (workPrecision τ δ η₀ η) := by
  let N := stages (workError τ δ η₀ η)
  let h := fun j => K (offerLimit K x j)
  let L := planned K x a ha U S h N
  have charge : Charges K x N h := fun i _ =>
    ⟨hp.trans ((final_big _ _ _).trans (K.grows _)),le_rfl⟩
  have steps : N ≤ x^103 := stages_le_pow hx ht hd he hη
  obtain ⟨ad,hn,price,width⟩ := planned_ready hx hp hs ha ax sub cap pt ht hd he hη rfl charge
  have lo := final_big K x N
  have paid := bill hx steps K
  have large := (E.grows _).trans paid
  have mid : splitDepth (offerLimit K x N) ≤ H 0 K x :=
    (E.grows _).trans ((E.grows _).trans large)
  have pos : 0 < (x:ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (ha.trans_le ax))
  have dr : Moves T g (L.support act 0) (2*workError τ δ η₀ η) := by
    intro u hu
    exact dg u (add_mono act U price ha (by simp [L,Layers.denom,planned]) hu)
  have eps : 0 ≤ workPrecision τ δ η₀ η :=
    (show 0 ≤ ((x:ℝ)^103)⁻¹ by positivity).trans (precision_lower hx ht hd he hη)
  obtain ⟨j,hj,y,res,old⟩ := via_retained ad scale le_rfl charge.endBound
    (pos.trans_le ht) ht1 (pos.trans_le hd) hd1 (pos.trans_le he) (pos.trans_le hη)
    (fun z m => opSet_mono _ lo (hz z m)) hn ex
    (Family.relax T inp eps le_rfl (fun _ => extMul_mono large))
    fg ng bg dr comm zero add wp (wx.trans lo)
    (Family.relax T keep eps le_rfl (fun _ => add_mono _ _ mid wp le_rfl))
  have lim := (charge.endBound j hj).2
  have low := (E.grows _).trans ((E.grows _).trans mid)
  refine ⟨offerLimit K x j,final_big _ _ _,lim.trans low,y,result_restrict res ?_,
    Family.relax T old eps le_rfl
      (fun _ => add_mono _ _ (lim.trans ((E.grows _).trans (E.grows _))) wp le_rfl)⟩
  intro v
  apply Finset.union_subset_union _ (Finset.Subset.refl _)
  exact add_mono _ _ le_rfl (Nat.mul_pos (by decide)
    (Nat.mul_pos (by decide) (L.denom_pos _))) (width j hj.le)

#print axioms adaptive_carry
end ConcreteF.TriEnergy.Positive
