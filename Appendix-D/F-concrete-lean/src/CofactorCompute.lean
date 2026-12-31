import CofactorOrder
import Mathlib.Data.Finset.Sort

/-!
# Executable version on ordered finite input arrays

The input is a finite column table A and an integral height vector h.
The algorithm uses the row and column orders supplied by the caller.
It only performs integer arithmetic on the finite data. The correctness
proof separately permits a real separator in its existence criterion.
-/

namespace ConcreteF
open Minors

variable {I J : Type*} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]

/-- Enumerate the rows and the selected columns by their supplied orders. -/
def ascending (s : Choice I J) : Minors.Ordering s :=
  ⟨(Fintype.orderIsoFinOfCardEq I s.property).toEquiv.symm, (s.val.orderIsoOfFin rfl).toEquiv⟩

def computeMinorDivisor (A : J → I → ℤ) (h : I → ℤ) (i : I) : ℤ :=
  ∑ s : Choice I J, let u := ordered A s (ascending s)
                    weight A h u * u i + weight A h (-u) * (-u) i

def computeMinorSquares (A : J → I → ℤ) (h : I → ℤ) : ℤ :=
  ∑ s : Choice I J, let u := ordered A s (ascending s)
                    (weight A h u)^2 + (weight A h (-u))^2

def minorTest (A : J → I → ℤ) (h : I → ℤ) : Bool :=
  decide (0 < computeMinorSquares A h)

theorem compute_minor_correct (A : J → I → ℤ) (h : I → ℤ) :
    computeMinorDivisor A h = minorDivisor A h ∧
    computeMinorSquares A h = minorSquares A h := by
  have eq := order_independent A h ascending
  exact ⟨(funext eq.1).symm, eq.2.symm⟩

theorem minor_test_iff (A : J → I → ℤ) (h : I → ℤ)
    (rank : ∀ x : I → ℝ, (∀ j, ∑ i, x i * (A j i : ℝ) = 0) → x = 0) :
    minorTest A h = true ↔
      ∃ x : I → ℝ, (∀ j, 0 ≤ ∑ i, x i * (A j i : ℝ)) ∧
        (∑ i, x i * (h i : ℝ)) < 0 := by
  rw [minorTest, decide_eq_true_eq, (compute_minor_correct A h).2]
  refine ⟨fun good => ?_, fun sep => (minorDivisor_spec A h rank sep).2.2⟩
  obtain ⟨pos, eq⟩ := minorDivisor_identity A h
  refine ⟨fun i => (minorDivisor A h i : ℝ), fun j => ?_, ?_⟩
  · simpa only [Int.cast_sum, Int.cast_mul] using (Int.cast_nonneg (R := ℝ) (pos j))
  · have neg := eq.trans_lt (neg_neg_of_pos good)
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_zero] using
      ((Int.cast_lt (R := ℝ)).mpr neg)

#print axioms compute_minor_correct
#print axioms minor_test_iff

end ConcreteF
