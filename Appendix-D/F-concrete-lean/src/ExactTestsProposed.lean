import ExactTestsBox

/-!
# Specialization of the executable search

The following is a Boolean expression at the two literal inputs of the
proposed example. This file proves an equality of expressions. It does
not evaluate the expression or establish either possible result.
-/

namespace ConcreteF

/-- The program applied to the proposed prime and radius. -/
def checkProposed : Bool := checkBox primeP radius

private theorem arguments {p m : ℕ} (hp : primeP = p) (hm : radius = m) :
    checkProposed = checkBox p m :=
  congrArg₂ checkBox hp hm

section
-- Keep exactly the exponentiation instance used in the Std-only
-- recursion of Radius.lean, avoiding reduction of the huge power.
local notation:80 a:81 " ^ₙ " b:80 =>
  @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat)) a b
set_option exponentiation.threshold 5000 in
theorem checkProposed_eq : checkProposed =
    checkBox (2^1279-1) (ExplicitCurve.H (10 ^ₙ 6) ExplicitCurve.identity (2 ^ₙ (2 ^ₙ 4096))) :=
  arguments (show primeP = (2^1279-1) from rfl) radius_exact

end

theorem checkProposed_bounded : checkProposed = true ↔
    ∃ a : RationalSections.Bounds.Candidate (DataMat dimD radius) radius,
       checkVector primeP radius (fun T => (a T).val) = true :=
  checkBox_bounded primeP radius

#print axioms checkProposed
#print axioms checkProposed_eq
#print axioms checkProposed_bounded
end ConcreteF
