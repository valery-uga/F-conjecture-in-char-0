import CofactorVertex
import Mathlib.Data.Fintype.Prod

/-!
# The signed minors in the separating divisor of Section 11

The argument A has a column A j : I → ℤ at each j : J, and the objective
is an integral vector h : I → ℤ. Every set of one fewer columns than rows
is counted once and both signs are used. Finite index sets are ordered by
the chosen equivalences with Fin, independently of whether any separator
exists. No optimization appears in the formula for the coefficients.
-/
noncomputable section
open scoped Classical
namespace ConcreteF

namespace Minors

abbrev Choice (I J : Type*) [Fintype I] := {S : Finset J // Fintype.card I = S.card + 1}

variable {I J : Type*} [Fintype I]

def order (s : Choice I J) : I ≃ Fin (s.val.card + 1) :=
  Fintype.equivFinOfCardEq s.property

def column (s : Choice I J) (j : Fin s.val.card) : J :=
  (s.val.equivFin.symm j).val

/-- Delete the i-th row of the array of selected columns. -/
def deleted (A : J → I → ℤ) (s : Choice I J) (i : I) :
    Matrix (Fin s.val.card) (Fin s.val.card) ℤ :=
  Matrix.of fun r k => A (column s k) ((order s).symm ((order s i).succAbove r))

/-- The exponent is zero based, so the first minor has positive sign. -/
def cofactor (A : J → I → ℤ) (s : Choice I J) (i : I) : ℤ :=
  (-1) ^ (order s i).val * (deleted A s i).det

/-- Both signs of the vector, indexed by the two values of Bool. -/
def signed (A : J → I → ℤ) (o : Choice I J × Bool) (i : I) : ℤ :=
  if o.2 then cofactor A o.1 i else -cofactor A o.1 i

variable [Fintype J]

/-- The integer weight L in the cofactor formula. -/
def weight (A : J → I → ℤ) (h u : I → ℤ) : ℤ :=
  max 0 (-(∑ i, u i * h i)) *
    ∏ j, if 0 ≤ ∑ i, u i * A j i then (1 : ℤ) else 0

end Minors

open Minors
variable {I J : Type*} [Fintype I] [Fintype J]

/-- Coefficient of the test at row i in equation (11.1). -/
def minorDivisor (A : J → I → ℤ) (h : I → ℤ) (i : I) : ℤ :=
  ∑ o : Choice I J × Bool, weight A h (signed A o) * signed A o i

/-- The sum of squares used for normalization. -/
def minorSquares (A : J → I → ℤ) (h : I → ℤ) : ℤ :=
  ∑ o : Choice I J × Bool, (weight A h (signed A o)) ^ 2

end ConcreteF
