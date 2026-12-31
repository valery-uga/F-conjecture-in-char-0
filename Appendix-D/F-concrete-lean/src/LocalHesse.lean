import LocalMarginal

/-!
# Hesse configurations supported on the finite list

The odd mass and the mixed-line conclusion for a Hesse placement,
using only the height entries in the prescribed finite set of labels.
-/

open Set TopologicalSpace Filter MeasureTheory
open scoped Classical ENNReal
open RationalSections.Rooted RationalSections.LabelHeight RationalSections.Compactness
noncomputable section
namespace ConcreteF

variable {k : Type*} [Field k] {S : Finset (RatFunc k)} {μ : Mass k} [IsFiniteMeasure μ]

theorem nine (h : CorrectOn μ S)
    (z : k) (hz : z^3 = 1) (ne : z ≠ 1)
    (a b : Hesse → k) (ch : chart (column z) a b) (inj : Function.Injective a)
    (hl : ∀ i, polynomials (affine a b) i ∈ S) :
    let l := polynomials (affine a b)
    μ {x | oddColors l x} = 4 ∧
    ∀ᵐ x ∂μ, oddColors l x → ∃ c : Swatch Hesse,
      x ∈ cylinderSet l c ∧ conclusion twelve (block c) := by
  let l := polynomials (affine a b)
  obtain ⟨mass,points⟩ := hesse z hz ne a b ch inj (weight μ l) block
    (fun _ => measureReal_nonneg) fun t ht =>
      polynomial_marginal h hl (affine_height a b inj t (by omega))
  obtain ⟨hf,he⟩ := outcome_mass (μ := μ) l (fun c => parityClaim (block c))
  refine ⟨?_,?_⟩
  · change μ {x | oddColors l x} = 4
    rw [odd_outcome,← ENNReal.ofReal_toReal hf,← Measure.real_def,he,mass]
    norm_num
  filter_upwards [observed_positive (μ := μ) l] with x hx
  intro ho
  have hm : x ∈ outcome l (fun c => parityClaim (block c)) :=
    (odd_outcome l) ▸ (show x ∈ {x | oddColors l x} from ho)
  obtain ⟨c,hc,hp⟩ := hm
  exact ⟨c,hc,points c (hx c hc) hp⟩

#print axioms nine
end ConcreteF
