import VecClip

/-!
# Interfaces for the disjoint-place comparison

The first two finite lists are allowed to depend on the windows. The
desired coverage level and error are fixed before those lists are chosen.
-/
open scoped Classical
open ConcreteF.Final
noncomputable section
namespace ConcreteF.TriEnergy
variable {k : Type*} [Field k] (T : Table k)

/-- The output of the disjoint comparison, for arbitrary admissible witnesses. -/
def DisjointTest (E : T.Active → Prop) (I J : Finset (Posn k)) (τ δ u : ℝ) : Prop :=
  ∀ f g : T.Point → ℝ, FiniteVec T f → FiniteVec T g → 0 ≤ f → 0 ≤ g →
    rootNorm T f ≤ 1 → rootNorm T g ≤ 1 →
    (∀ a ∈ I, rootNorm T (shift T a f - f) ≤ u) →
    (∀ a ∈ J, rootNorm T (shift T a g - g) ≤ u) →
    mass T.wt (fun i => E i ∧ τ ≤ f (row T T.core i) ∧ τ ≤ g (row T T.core i)) ≤ δ

/-- The finite translation exclusion (5). -/
def TranslationExclusion (E : T.Active → Prop) (C : Finset (Posn k)) (α η : ℝ) : Prop :=
  ∀ h : T.Point → ℝ, FiniteVec T h → 0 ≤ h → (∀ i, h i ≤ 1) → rootNorm T h ≤ 1 →
    (∀ a ∈ C, rootNorm T (shift T a h - h) ≤ η) → T.energyOn E h < α

/-- Data used in deriving (6): after averaging g using motions from I, a
motion in C factors into a motion controlling that average and a motion
from J commuting with all summands. -/
def SplitAverage (C I J : Finset (Posn k)) (u : ℝ) : Prop :=
  ∀ g : T.Point → ℝ, FiniteVec T g → 0 ≤ g → rootNorm T g ≤ 1 →
    ∃ (A : Finset (Posn k)) (q : ↥A → ℝ), A ⊆ I ∧ IsLaw q ∧
      let b := avgShift T q Subtype.val g
      (∀ a ∈ A, rootNorm T (shift T a b - b) ≤ u) ∧
      ∀ c ∈ C, ∃ x y : Posn k, c = x*y ∧ y ∈ J ∧ (∀ a ∈ A, Commute y a) ∧
          rootNorm T (shift T x b - b) ≤ u

end ConcreteF.TriEnergy
