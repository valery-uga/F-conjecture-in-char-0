import Families

/-!
# Transport of the integral separator to the moduli space

The numerical argument works with a finite set S of rational functions.
The marks of the theorem instead have names 0, …, m−1. We keep track of
the bijection explicitly. A retained set of labels and a partition move in
opposite directions. There is no averaging over permutations of the marks.
-/

open RationalSections.LabelHeight
open scoped Classical
noncomputable section
namespace ZeroMain

variable {A : Type} {C : Type*}

/-- Transport the retained labels along an equivalence. -/
def moveLabels (e : C ≃ A) (T : PsiIndex C) : PsiIndex A :=
  ⟨T.val.map e.toEmbedding, by rw [Finset.card_map]; exact T.property⟩

/-- Read a partition in the old names, fixing ∞. -/
def readParts (e : C ≃ A) (c : RootedPartition A) : RootedPartition C :=
  ⟨c.val ∘ e.optionCongr, c.property.1, c.property.2.comp e.optionCongr.surjective⟩

theorem readParts_image (e : C ≃ A) (c : RootedPartition A) (T : PsiIndex C) :
    (fun i => c.val (some i)) '' ((moveLabels e T).val : Set A) =
      (fun j => (readParts e c).val (some j)) '' (T.val : Set C) := by
  change (fun i => c.val (some i)) '' (T.val.map e.toEmbedding : Set A) = _
  rw [Finset.coe_map, Set.image_image]
  rfl

theorem moveLabels_image {K : Type*} [Field K] {S : Finset (RatFunc K)}
    (e : ↥S ≃ A) (y : A → RatFunc K) (hy : ∀ i, y (e i) = i.val) (T : PsiIndex ↥S) :
    (moveLabels e T).val.image y = T.val.image Subtype.val := by
  have h : y ∘ e.toEmbedding = Subtype.val := funext hy
  change (T.val.map e.toEmbedding).image y = _
  rw [Finset.map_eq_image, Finset.image_image, h]

namespace Space.StandardFacts

universe u
variable {L : Type u} [Field L] {M : Space L A}
variable (G : M.StandardFacts) {K : Type*} [Field K] {S : Finset (RatFunc K)}

/-- The numerical functional of the integral divisor ∑ a_T π_T^*ψ_∞. -/
def divisor (e : ↥S ≃ A) (a : PsiIndex ↥S → ℤ) : M.classes.N₁ →ₗ[ℝ] ℝ :=
  ∑ T, (a T : ℝ) • (G.retain (moveLabels e T)).num.test

theorem divisor_F (e : ↥S ≃ A) (a : PsiIndex ↥S → ℤ) (c : RootedPartition A) :
    G.divisor e a (M.classes.F c) =
      colorTest a (fun j => (readParts e c).val (some j)) := by
  rw [divisor, LinearMap.sum_apply, colorTest]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [LinearMap.smul_apply, smul_eq_mul, CurveClasses.Forget.on_F, readParts_image]

theorem divisor_family [IsAlgClosed L] [Infinite L]
    (e : ↥S ≃ A) (a : PsiIndex ↥S → ℤ)
    (σ : K →+* L) (y : A → RatFunc K) (hy : ∀ i, y (e i) = i.val)
    {f : M.Curve} (hf : M.Realizes (fun i => mapRatFunc σ (y i)) f) :
    G.divisor e a (M.cycle f) =
      ∑ T, (a T : ℝ) * H (T.val.image Subtype.val) := by
  rw [divisor, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [LinearMap.smul_apply, smul_eq_mul, Retain.on_family _ σ y hf, moveLabels_image e y hy]

/-- The finite obstruction yields a strictly separating divisor. This is
valid for every realization of the labelled family, over every embedding. -/
theorem separates [IsAlgClosed L] [Infinite L]
    (e : ↥S ≃ A) (σ : K →+* L) (y : A → RatFunc K) (hy : ∀ i, y (e i) = i.val)
    {f : M.Curve} (hf : M.Realizes (fun i => mapRatFunc σ (y i)) f)
    {a : PsiIndex ↥S → ℤ} (ha : Separates S a) :
    (∀ c, 0 < G.divisor e a (M.classes.F c)) ∧
      G.divisor e a (M.cycle f) < 0 ∧ M.cycle f ∉ M.classes.FCone := by
  have pos (c : RootedPartition A) : 0 < G.divisor e a (M.classes.F c) := by
    rw [G.divisor_F]
    exact ha.partition _
  have neg := (G.divisor_family e a σ y hy hf).trans_lt ha.2
  exact ⟨pos, neg, fun h => (not_le.mpr neg)
    (M.classes.nonneg_of_mem _ (fun c => (pos c).le) h)⟩

end Space.StandardFacts
end ZeroMain
