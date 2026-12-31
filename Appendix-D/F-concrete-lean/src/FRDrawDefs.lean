import FRBase

/-!
# The integral Hesse columns and admissible finite matrices

The first coordinate of an affine point is its slope. Projection uses
the inverse on units, so the formulas are defined in any commutative ring.
-/
open scoped Classical Matrix
open RationalSections.Rooted RationalSections.Blocks.IntegralHesse
noncomputable section
namespace ConcreteF.Final

abbrev Mat3 (R : Type*) := Matrix (Fin 3) (Fin 3) R
abbrev Vec3 (R : Type*) := Fin 3 → R

variable {R : Type*} [CommRing R]

def evalPair (ζ : R) (a : Pair) : R := (a.1 : R) + a.2 * ζ

def hcol (ζ : R) (i : Hesse) : Vec3 R :=
  ![evalPair ζ (col i).1, evalPair ζ (col i).2.1, evalPair ζ (col i).2.2]

def normPt (u : Vec3 R) : Pt R :=
  (Ring.inverse (u 2) * u 0, Ring.inverse (u 2) * u 1)

def drawPt (ζ : R) (M : Mat3 R) (i : Hesse) : Pt R :=
  normPt (M *ᵥ hcol ζ i)

def retained (ζ : R) (M : Mat3 R) : Prop :=
  IsUnit M.det ∧ (∀ i, IsUnit ((M *ᵥ hcol ζ i) 2)) ∧
    ∀ i j, i ≠ j → IsUnit ((drawPt ζ M j).1 - (drawPt ζ M i).1)

abbrev DrawMatrices (ζ : R) := {M : Mat3 R // retained ζ M}

end ConcreteF.Final
