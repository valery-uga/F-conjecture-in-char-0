import Separation

/-!
# Theorem 1.1 of f-conjecture-zero.tex

The labels are Option (Fin m). Lean numbers the finite labels from 0,
so z 0, z 1, z 2 are the paper's z₁, z₂, z₃. The field and enumeration
are fixed before the threshold, and the embedding and geometry afterwards.
-/

open CategoryTheory AlgebraicGeometry Filter
open scoped Classical
open RationalSections RationalSections.LabelHeight
noncomputable section
namespace ZeroMain

universe u
variable {K : Type} [Field K] {L : Type u} [Field L] {m : ℕ}

/-- The first m entries, with their original indices. -/
def firstMarks (z : ℕ → RatFunc K) (m : ℕ) (i : Fin m) := z i.val

/-- Match the elements of the finite set with their positions in the list. -/
def positions (z : ℕ → RatFunc K) (hz : Function.Injective z) (m : ℕ) :
    ↥((Finset.range m).image z) ≃ Fin m :=
  (Equiv.ofBijective (fun i : Fin m =>
    (⟨z i.val, Finset.mem_image_of_mem z (Finset.mem_range.mpr i.isLt)⟩ :
      ↥((Finset.range m).image z))) (by
        constructor
        · intro i j h
          exact Fin.ext (hz (congrArg Subtype.val h))
        · rintro ⟨y, hy⟩
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
          exact ⟨⟨i, Finset.mem_range.mp hi⟩, rfl⟩)).symm

theorem prefix_positions (z : ℕ → RatFunc K) (hz : Function.Injective z) (m : ℕ)
    (i : ↥((Finset.range m).image z)) :
    firstMarks z m (positions z hz m i) = i.val :=
  congrArg Subtype.val ((positions z hz m).symm_apply_apply i)

theorem distinct (σ : K →+* L) (z : ℕ → RatFunc K) (hz : Function.Injective z)
    (m : ℕ) : Function.Injective (fun i => mapRatFunc σ (firstMarks z m i)) :=
  (mapRatFunc σ).injective.comp (hz.comp Fin.val_injective)

/-- c_m as an L-morphism from Proj L[X₀,X₁]. The target is the supplied
proper scheme with the root at infinity and m ordered finite marks. -/
def c (σ : K →+* L) (z : ℕ → RatFunc K) (hz : Function.Injective z)
    {M : Space L (Fin m)} (G : M.StandardFacts) : M.Curve :=
  (G.extend _ (distinct σ z hz m)).choose

/-- The defining configuration of the curve, with uniqueness on all of ℙ¹. -/
theorem c_spec [Infinite L] (σ : K →+* L) (z : ℕ → RatFunc K) (hz : Function.Injective z)
    {M : Space L (Fin m)} (G : M.StandardFacts) :
    M.Realizes (fun i => mapRatFunc σ (z i.val)) (c σ z hz G) ∧
    ∀ f : M.Curve, M.Realizes (fun i => mapRatFunc σ (z i.val)) f → f = c σ z hz G := by
  have h := (G.extend _ (distinct σ z hz m)).choose_spec
  exact ⟨h, fun _ hf => hf.unique h⟩

/-- For m ≥ 3 the four-point projection splits the normalized family. -/
theorem c_embedding [Infinite L] (σ : K →+* L) (z : ℕ → RatFunc K)
    (hz : Function.Injective z) (h₀ : z 0 = 0) (h₁ : z 1 = 1) (h₂ : z 2 = RatFunc.X)
    (hm : 3 ≤ m) {M : Space L (Fin m)} (G : M.StandardFacts) :
    ∃ π : M.X ⟶ P1 L, (c σ z hz G).val ≫ π = 𝟙 _ ∧
      IsClosedImmersion (c σ z hz G).val := by
  apply (c_spec σ z hz G).1.section_of_normalized G.four
    (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) (k := ⟨2, hm⟩)
  · simp only [h₀, map_zero]
  · simp only [h₁, map_one]
  · simp only [h₂, mapRatFunc_X]

/-- The same integral coefficients work for all embeddings and every
choice of the geometric data. Normalization is unnecessary for the signs. -/
theorem uniform_separation {p : ℕ} (hp : p.Prime) (large : 2^816 < p)
    (z : ℕ → RatFunc (OneField.field p)) (hz : Function.Bijective z) :
    ∀ᶠ m in atTop, ∃ a : PsiIndex ↥((Finset.range m).image z) → ℤ,
      ∀ (L : Type u) [Field L] [IsAlgClosed L] [CharZero L] (σ : OneField.field p →+* L)
        (M : Space L (Fin m)) (G : M.StandardFacts),
        let D := G.divisor (positions z hz.1 m) a
        (∀ b, 0 < D (M.classes.F b)) ∧
        D (M.cycle (c σ z hz.1 G)) < 0 ∧
        M.cycle (c σ z hz.1 G) ∉ M.classes.FCone := by
  obtain ⟨_, _, obstruction⟩ := Localization.numerical_obstruction hp large.le
  filter_upwards [obstruction z hz.2] with m bad
  obtain ⟨a, ha⟩ := integral_separator _ bad
  refine ⟨a, ?_⟩
  intro L _ _ _ σ M G
  exact G.separates (positions z hz.1 m) σ (firstMarks z m) (prefix_positions z hz.1 m)
    (c_spec σ z hz.1 G).1 ha

/-- Theorem 1.1 (thm:main), conditional on the standard geometric facts
of §3. The threshold may depend on p and z. It works simultaneously
over all algebraically closed characteristic-zero extensions. -/
theorem theorem_1_1 {p : ℕ} (hp : p.Prime) (large : 2^816 < p)
    (z : ℕ → RatFunc (CyclotomicField (3*p) ℚ)) (hz : Function.Bijective z)
    (h₀ : z 0 = 0) (h₁ : z 1 = 1) (h₂ : z 2 = RatFunc.X) :
    ∃ N : ℕ, 3 ≤ N ∧ ∀ m ≥ N,
      ∀ (L : Type u) [Field L] [IsAlgClosed L] [CharZero L]
        (σ : CyclotomicField (3*p) ℚ →+* L)
        (M : Space L (Fin m)) (G : M.StandardFacts),
        IsClosedImmersion (c σ z hz.1 G).val ∧
        M.cycle (c σ z hz.1 G) ∉ M.classes.FCone := by
  obtain ⟨n, hn⟩ := eventually_atTop.mp (uniform_separation.{u} hp large z hz)
  refine ⟨max 3 n, le_max_left _ _, ?_⟩
  intro m hm L _ _ _ σ M G
  obtain ⟨hm₃, hmn⟩ := max_le_iff.mp hm
  obtain ⟨_, _, emb⟩ := c_embedding σ z hz.1 h₀ h₁ h₂ hm₃ G
  obtain ⟨_, sep⟩ := hn m hmn
  exact ⟨emb, (sep L σ M G).2.2⟩

#print axioms c_spec
#print axioms c_embedding
#print axioms uniform_separation
#print axioms theorem_1_1
end ZeroMain
