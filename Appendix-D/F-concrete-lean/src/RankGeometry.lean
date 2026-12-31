import RankFormula
import Cofactor

/-!
# The signed minor divisor on the original moduli space

The signs on F-curves and the identity with the sum of squares
hold on every family. Strict negativity is equivalent to an integer
test on the finite list. The geometric part invokes only StandardFacts.
-/
open RationalSections.LabelHeight
open ZeroMain
open scoped Classical
noncomputable section
namespace ConcreteF

variable {K : Type*} [Field K] (S : Finset (RatFunc K))

theorem minor_identity :
    (∀ j : ↥(fCols ↥S), 0 ≤ ∑ T, minorCoeffs S T * j.val T) ∧
    (∑ T, minorCoeffs S T * integralHeight S T) = -minorTotal S :=
  minorDivisor_identity (fMatrix ↥S) (integralHeight S)

theorem minor_integer (bad : ¬decomposed S) :
    integerTests S (minorCoeffs S) (minorTotal S) :=
  minorDivisor_spec (fMatrix ↥S) (integralHeight S) (fCols_rank ↥S) (real_separator S bad)

/-- Only the scalar test remains after fixing the labels. -/
theorem minor_pos_iff : 0 < minorTotal S ↔ ¬decomposed S := by
  refine ⟨fun pos => ?_, fun bad => (minor_integer S bad).2.2⟩
  exact minor_integer_suffices S ⟨(minor_identity S).1, (minor_identity S).2, pos⟩

theorem minor_zero_iff : minorTotal S = 0 ↔ decomposed S := by
  have hz : minorTotal S = 0 ↔ ¬ 0 < minorTotal S := by
    rw [not_lt]
    exact ⟨le_of_eq, fun h => le_antisymm h (minorTotal_nonneg S)⟩
  rw [hz, minor_pos_iff, not_not]

variable {A : Type} {L : Type*} [Field L] {M : Space L A}

/-- F-nefness is independent of any certificate of nonmembership. -/
theorem minor_f_nef (e : ↥S ≃ A) (G : M.StandardFacts) (c : RootedPartition A) :
    0 ≤ G.divisor e (minorCoeffs S) (M.classes.F c) := by
  rw [G.divisor_F, ← cast_column_sum]
  exact Int.cast_nonneg ((minor_identity S).1 (asCol _ (readParts e c)))

theorem minor_value [IsAlgClosed L] [Infinite L]
    (e : ↥S ≃ A) (σ : K →+* L) (y : A → RatFunc K) (hy : ∀ i, y (e i) = i.val)
    (G : M.StandardFacts) {f : M.Curve}
    (hf : M.Realizes (fun i => mapRatFunc σ (y i)) f) :
    G.divisor e (minorCoeffs S) (M.cycle f) = -(minorTotal S : ℝ) := by
  rw [G.divisor_family e _ σ y hy hf, ← cast_height_sum, (minor_identity S).2, Int.cast_neg]

theorem minor_negative_iff [IsAlgClosed L] [Infinite L]
    (e : ↥S ≃ A) (σ : K →+* L) (y : A → RatFunc K) (hy : ∀ i, y (e i) = i.val)
    (G : M.StandardFacts) {f : M.Curve}
    (hf : M.Realizes (fun i => mapRatFunc σ (y i)) f) :
    G.divisor e (minorCoeffs S) (M.cycle f) < 0 ↔ ¬decomposed S := by
  rw [minor_value S e σ y hy G hf, neg_neg_iff_pos, Int.cast_pos, minor_pos_iff]

theorem minor_geometry [IsAlgClosed L] [Infinite L]
    (bad : ¬decomposed S)
    (e : ↥S ≃ A) (σ : K →+* L) (y : A → RatFunc K) (hy : ∀ i, y (e i) = i.val)
    (G : M.StandardFacts) {f : M.Curve}
    (hf : M.Realizes (fun i => mapRatFunc σ (y i)) f) :
    divisorConclusion S e G f (minorCoeffs S) (minorTotal S) :=
  integerTests_geometry S (minor_integer S bad) e σ y hy G hf

#print axioms minor_identity
#print axioms minor_integer
#print axioms minor_pos_iff
#print axioms minor_zero_iff
#print axioms minor_f_nef
#print axioms minor_value
#print axioms minor_negative_iff
#print axioms minor_geometry
end ConcreteF
