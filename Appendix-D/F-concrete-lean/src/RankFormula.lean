import RankDegree
import CofactorDefs

/-!
# The exact matrix, objective and cofactor arrays for a list of rational functions

The index of a column is its incidence vector. `asCol_surjective` and
`asCol_eq_iff` show that each unordered four-partition of the marked set
contributes exactly once.
-/
open RationalSections.LabelHeight
open ZeroMain
open scoped Classical
noncomputable section
namespace ConcreteF

variable {K : Type*} [Field K] (S : Finset (RatFunc K))

def fMatrix (A : Type*) [Fintype A] (j : ↥(fCols A)) : PsiIndex A → ℤ := j.val

/-- The coefficient vector of the integral divisor of equation (11.1). -/
def minorCoeffs : PsiIndex ↥S → ℤ :=
  minorDivisor (fMatrix ↥S) (integralHeight S)

/-- The integer used to normalize the negative degree to -1. -/
def minorTotal : ℤ := minorSquares (fMatrix ↥S) (integralHeight S)

theorem minorTotal_nonneg : 0 ≤ minorTotal S := by
  unfold minorTotal minorSquares
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Independent of a separation argument, the two non-strict inequalities
and a strictly positive normalizing integer would disprove decomposability. -/
theorem minor_integer_suffices (h : integerTests S (minorCoeffs S) (minorTotal S)) :
    ¬decomposed S := integerTests_obstruct _ h

#print axioms minorTotal_nonneg
#print axioms minor_integer_suffices
end ConcreteF
