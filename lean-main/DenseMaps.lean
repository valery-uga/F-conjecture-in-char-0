import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# Uniqueness on a dense set of parameters

The source of the test points may be any scheme. In the applications it is
the spectrum of the ground field. Equality on a dense set means equality of
the corresponding morphisms, including the maps on residue fields.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Filter

namespace ZeroMain

universe u

variable {S D P X : Scheme.{u}}

/-- A cofinite family of test maps determines an over-morphism from a reduced
scheme to a separated scheme, provided the images remain dense after any
finite deletion. -/
theorem eq_of_cofinite [IsReduced P] {α : Type*} (a : α → (D ⟶ P))
    (hd : ∀ s : Set α, s ∈ cofinite → Dense (⋃ i ∈ s, Set.range (a i)))
    {f g : P ⟶ X} (q : X ⟶ S) [IsSeparated q] (h : f ≫ q = g ≫ q)
    (he : ∀ᶠ i in cofinite, a i ≫ f = a i ≫ g) : f = g := by
  suffices IsDominant (equalizer.ι f g) from
    ext_of_isDominant_of_isSeparated q h (equalizer.ι f g) (equalizer.condition _ _)
  refine ⟨Dense.mono ?_ (hd {i | a i ≫ f = a i ≫ g} he)⟩
  intro x hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  obtain ⟨e, y, rfl⟩ := Set.mem_iUnion.mp hi
  refine ⟨equalizer.lift (a i) e y, ?_⟩
  rw [← Scheme.Hom.comp_apply, equalizer.lift_ι]

/-- A section of a separated morphism is a closed immersion. -/
theorem closed_of_retraction (f : P ⟶ X) (r : X ⟶ P) [IsSeparated r]
    (h : f ≫ r = 𝟙 P) : IsClosedImmersion f := by
  have : IsClosedImmersion (f ≫ r) := by rw [h]; infer_instance
  exact IsClosedImmersion.of_comp f r

end ZeroMain
