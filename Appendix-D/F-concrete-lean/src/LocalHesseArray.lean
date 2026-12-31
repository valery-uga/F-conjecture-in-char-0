import LocalEightArray
import LocalHesseOps
import LocalHesseLift

/-!
# The odd event in a finite array

The exact mass four on a global placement, and the pointwise mixed-line
conclusion on each positive row of the input array. The assertions also
apply to a placement retained after reduction at a single finite place.
-/
open Set Filter MeasureTheory
open scoped Classical ENNReal Matrix
open RationalSections RationalSections.Rooted RationalSections.LabelHeight
noncomputable section
namespace ConcreteF.Final

variable {K I : Type*} [Field K] [Fintype I]
    {S : Finset (RatFunc K)} {wt : I → ℝ} {χ : I → RatFunc K → Fin 4}
    {z : K} {M : Mat3 K}

theorem parity_proper {x : RatFunc K → Fin 4} {f : Hesse → RatFunc K}
    (h : Blocks.parity (x ∘ f)) : ∃ t, Compactness.seen t x :=
  allActive_proper (x := x) (f := f) ⟨odd_uses h.1,odd_uses h.2.1,odd_uses h.2.2⟩

theorem arrayMass_parity (hw : ∀ i, 0 ≤ wt i) (f : Hesse → RatFunc K) :
    (arrayMass wt χ).real {x | oddColors f x} =
      mass wt (fun i => Blocks.parity (χ i ∘ f)) :=
  arrayMass_real hw (fun x => Blocks.parity (x ∘ f))
    (odd_measurable f) (fun _ hx => parity_proper hx)

theorem array_draw_odd (h : ArrayLaw S wt χ) (hw : ∀ i, 0 ≤ wt i)
    (hz : z^3 = 1) (ne : z ≠ 1) (hm : retained z M)
    (hl : ∀ i, drawLabels z M i ∈ S) :
    mass wt (fun i => Blocks.parity (χ i ∘ drawLabels z M)) = 4 := by
  rw [← arrayMass_parity hw,Measure.real_def,(nine_draw (h.correct hw) hz ne hm hl).1]
  norm_num

theorem array_draw_pattern (h : ArrayLaw S wt χ) (hw : ∀ i, 0 ≤ wt i)
    (hz : z^3 = 1) (ne : z ≠ 1) (hm : retained z M)
    (hl : ∀ i, drawLabels z M i ∈ S) (i : I) (hi : 0 < wt i)
    (odd : Blocks.parity (χ i ∘ drawLabels z M)) :
    ∃ c : Swatch Hesse, χ i ∘ drawLabels z M = c.val ∧ conclusion twelve (block c) := by
  let P := fun x : RatFunc K → Fin 4 =>
    Blocks.parity (x ∘ drawLabels z M) →
    ∃ c : Swatch Hesse, x ∘ drawLabels z M = c.val ∧ conclusion twelve (block c)
  have ae : ∀ᵐ x ∂arrayMass wt χ, P x.val := (nine_draw (h.correct hw) hz ne hm hl).2
  exact arrayMass_at P ae i hi (parity_proper odd) odd

theorem array_draw_odd_ops {w : K} {d : ℕ}
    (h : ArrayLaw S wt χ) (hw : ∀ i, 0 ≤ wt i)
    (hz : z^3 = 1) (ne : z ≠ 1) (hm : retained z M)
    (hs : opSet w (d+7) ⊆ S)
    (ez : RatFunc.C z ∈ opSet w d) (em : ∀ i j, RatFunc.C (M i j) ∈ opSet w d) :
    mass wt (fun i => Blocks.parity (χ i ∘ drawLabels z M)) = 4 :=
  array_draw_odd h hw hz ne hm (fun i => hs (draw_mem_ops ez em i))

theorem array_lifted_odd {O R : Type*} [CommRing O] [CommRing R] [Nontrivial R]
    {L : QuotientLift O K R} {ζ : O} {A : Mat3 O} {w : K} {d : ℕ}
    (h : ArrayLaw S wt χ) (hw : ∀ i, 0 ≤ wt i)
    (hz : (L.emb ζ)^3 = 1) (ne : L.emb ζ ≠ 1) (hm : retained (L.red ζ) (L.red.mapMatrix A))
    (hs : opSet w (d+7) ⊆ S)
    (ez : RatFunc.C (L.emb ζ) ∈ opSet w d)
    (em : ∀ i j, RatFunc.C (L.emb (A i j)) ∈ opSet w d) :
    mass wt (fun i => Blocks.parity (χ i ∘ drawLabels (L.emb ζ) (L.emb.mapMatrix A))) = 4 :=
  array_draw_odd_ops h hw hz ne (QuotientLift.retained_of_reduction hm) hs ez em

#print axioms array_draw_odd
#print axioms array_draw_pattern
#print axioms array_lifted_odd
end ConcreteF.Final
