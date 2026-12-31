import TagTransfer

/-! Extend a positive dilation family to a matched additive action.
The output drift is set before the width and the final tests. -/
open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.Motions ExplicitCurve
open RationalSections.Localization (PrimeOf AllPlaces placeNorm)
noncomputable section
namespace ConcreteF.TriEnergy.Positive
open Signed
set_option maxHeartbeats 950000
set_option maxRecDepth 4800
attribute [local irreducible] ConcreteF.dimD ConcreteF.primeP

variable {act : Ground → Posn Ground} {D : Groundˣ → Posn Ground}
  {S : Places} {t : ℝ} {x : ℕ} {L : Layers} {N : ℕ} {T : Table Ground}
  {g : T.Point → ℝ} {f : ↥S → T.Point → ℝ}
  {ε ξ τ u δ η η₀ : ℝ} {F : T.Active → Prop} {h : ℕ → ℕ}

theorem transfer (ad : Adequate L S x t ε) (scale : Signed.Scales act D)
    (length : jump h N ≤ L.steps) (price : ∀ j < N, primeP ≤ h j ∧ h j ≤ x)
    (rt : Rates τ (clipSize τ δ) u ε ξ δ η)
    (he : 0 < ε) (he1 : ε ≤ 1) (hn : 4 ≤ (N:ℝ)*ε^2) (sm : ξ ≤ ε^2/4)
    (inp : Family T f (fun v : ↥S => extMul D {v.val} t (selectionDepth x)) ξ)
    (hg : FiniteVec T g) (ng : 0 ≤ g) (bg : rootNorm T g ≤ 1)
    (dg : Moves T g (L.support act 0) (2*ε))
    (sep : ∀ j < L.steps, ∀ C, DisjointTest T F (cutTests act L S (splitDepth x) j C)
      (cutTests act L S (splitDepth x) j (complementCut C)) (level τ δ) (δ/10^6) u) :
    ∃ j < N, ∃ q : ↥(subProd L act h j) → ℝ, IsLaw q ∧
      Result T F (radial T f (fullCut ↥S)) g (fun i => avgShift T q Subtype.val (f i))
        (targets act D S t (h j) (4*(2*L.denom (jump h j)))) τ (level τ δ) δ η := by
  have le : selectionDepth x ≤ L.depth := (Nat.le_succ _).trans ad.price
  have step (z : ℕ) : z ≤ splitDepth z := (E.grows _).trans (E.grows _)
  have pr (j : ℕ) (hj : j < N) : primeP ≤ h j ∧ h j ≤ selectionDepth x :=
    ⟨(price j hj).1,(price j hj).2.trans ((step x).trans (step _))⟩
  obtain ⟨j,hj,q,hq,avg⟩ := choose_transfer scale le length pr ad.count he he1 hn rt.hx sm inp
  have out := jump_outer length hj
  have inc := jump_below L act h j
  have m : Moves T g (subProd L act h j) (2*ε) :=
    fun p hp => dg _ (L.support_start (L.inside scale _ out (inc hp)))
  exact ⟨j,hj,q,hq,from_mixed T rt inp hg ng bg hq m (inc.trans (L.products_tests scale _))
    (dynamic_requests scale ad out (price j hj).2) avg (sep _ out)⟩

#print axioms transfer
end ConcreteF.TriEnergy.Positive
