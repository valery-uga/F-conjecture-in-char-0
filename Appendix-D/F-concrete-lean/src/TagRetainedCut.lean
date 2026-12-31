import TagRetain

/-! Contraction by a scalar group with the row exclusion on another additive direction. -/
open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.Motions ExplicitCurve
open RationalSections.Localization (PrimeOf AllPlaces placeNorm)
noncomputable section
namespace ConcreteF.TriEnergy.Positive
open Signed
set_option maxHeartbeats 900000
set_option maxRecDepth 4900
attribute [local irreducible] ConcreteF.dimD ConcreteF.primeP

variable {act retain : Ground → Posn Ground} {D : Groundˣ → Posn Ground}
  {S : Places} {t : ℝ} {x w : ℕ} {L : Layers} {T : Table Ground}
  {g : T.Point → ℝ} {f : ↥S → T.Point → ℝ}
  {τ δ η η₀ : ℝ} {F : T.Active → Prop} {h : ℕ → ℕ}

theorem via_retained
    (ad : Adequate L S x t (workError τ δ η₀ η)) (scale : Signed.Scales act D)
    (length : jump h (stages (workError τ δ η₀ η)) ≤ L.steps)
    (price : ∀ j < stages (workError τ δ η₀ η), primeP ≤ h j ∧ h j ≤ x)
    (ht : 0 < τ) (ht1 : τ ≤ 1) (hd : 0 < δ) (hd1 : δ ≤ 1) (he : 0 < η₀) (hη : 0 < η)
    {Z : Finset Ground} (hz : ∀ z ∈ Z, RatFunc.C z ∈ opSet omegaK x)
    (hn : Tree.levels (cutError τ δ η₀/2) ≤ x)
    (ex : TranslationExclusion T F (Z.image retain) (compareMass τ δ) η₀)
    (inp : Family T f (fun v : ↥S => extMul D {v.val} t (selectionDepth x))
      (workPrecision τ δ η₀ η))
    (hg : FiniteVec T g) (ng : 0 ≤ g) (bg : rootNorm T g ≤ 1)
    (dg : Moves T g (L.support act 0) (2*workError τ δ η₀ η))
    (comm : ∀ u v, Commute (retain u) (act v))
    (zero : retain 0 = 1) (add : ∀ a b, retain (a+b) = retain a * retain b)
    (wp : 0 < w) (cap : w ≤ x)
    (keep : Family T f (Positive.singles retain S (splitDepth x) w)
      (workPrecision τ δ η₀ η)) :
    ∃ j < stages (workError τ δ η₀ η), ∃ y : ↥S → T.Point → ℝ,
      Result T F (radial T f (fullCut ↥S)) g y
        (targets act D S t (h j) (4*(2*L.denom (jump h j)))) τ (level τ δ) δ η ∧
      Family T y (Positive.singles retain S (splitDepth x) w) (workPrecision τ δ η₀ η) := by
  have hu : 0 < cutError τ δ η₀ :=
    separationError_pos (level_bounds ht ht1 hd hd1).1 (by positivity) he
  obtain ⟨rt,pos,one,_,sm,_⟩ := cut_rates ht ht1 hd hd1 hu hη
  have sep := cut_separations retain S zero add ad.large le_rfl wp cap
    (fun v hv => ad.cap v (ad.sub hv)) hz ht ht1 hd hd1 he hn T F ex
  exact transfer_retaining ad scale length price rt pos one (stages_bound pos) sm inp
    hg ng bg dg comm keep sep

#print axioms via_retained
end ConcreteF.TriEnergy.Positive
