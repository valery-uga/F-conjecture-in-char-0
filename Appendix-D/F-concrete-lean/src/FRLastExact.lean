import FRLastTight
import FRBadLift

/-!
# The second-partner estimate for the actual lifted colors

This form of row 6 uses the movement of colors, the forbidden pattern
on the original sections, and the upper bound on the triple moment.
All inputs that still have to be supplied by the construction are
explicit parameters.
-/
open scoped Classical
open RationalSections.Rooted RationalSections.Blocks.IntegralHesse
open RationalSections.Compactness
noncomputable section
namespace ConcreteF.Final.QuotientLift

variable {O k R I A : Type*} [CommRing O] [Field k] [CommRing R] [Nontrivial R]
  [Fintype R] [Fintype I] [Fintype A] {L : QuotientLift O k R} {w : k} {d : ℕ}

/-- The explicit 2^15 coefficient in row 6. For a sum over places
the bounds e and T may each depend on the place. -/
theorem last_with_lifts (hl : L.SmallLifts w d) {wt : I → ℝ} (hw : ∀ i, 0 ≤ wt i)
    {χ : I → RatFunc k → Fin 4} {e h θ η T : ℝ} (move : L.Movement w (d+5) wt χ e)
    (ex : ∀ i, 0 < wt i → ExcludesOn (opSet w (d+2)) (χ i)) (p : Paint)
    (hh : 0 < h) (h1 : h ≤ 1) (hwQ : 2^16 * nonunitRate R ≤ h^10)
    (he : 0 ≤ e) (hθ : h ≤ θ) (hη : 0 < η)
    {X : A → Hesse → Pt R} (law : DrawLaw X)
    (i j k' m : Hesse) (gen : general i j k') (im : i ≠ m) (km : k' ≠ m)
    (col : ¬general i k' m)
    (raw : wgt wt (fun r =>
      area (p.val ∘ L.colors (χ r)) 1 * area (p.val ∘ L.colors (χ r)) 2 *
        area (p.val ∘ L.colors (χ r)) 3) ≤ T) :
    wgt wt (fun r => prob fun a => lastCase (p.val ∘ L.colors (χ r))
      (X a i) (X a j) (X a k') (X a m) θ η) ≤
      8*h/η * T + 2^15 * (h^9)⁻¹ * e := by
  have b := bad_bound hl hw move ex p hh h1 hwQ he
  have t := last_bound_tight wt hw (fun r => p.val ∘ L.colors (χ r)) law hh hθ hη
    (show 0 ≤ 2^14 * (h^9)⁻¹ * e by positivity) b i j k' m gen im km col
  refine t.trans (add_le_add (mul_le_mul_of_nonneg_left raw (by positivity)) ?_)
  exact le_of_eq (by ring)

#print axioms last_with_lifts
end ConcreteF.Final.QuotientLift
