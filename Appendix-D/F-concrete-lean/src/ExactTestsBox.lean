import ExactTests
import ExactHeightData

/-!
# The finite Boolean on two natural-number parameters

The position of every mark is determined by the input pair p,m. The
search uses integer arithmetic and finite collections. It is deliberately
left as a function so loading this module need not evaluate the enormous
arguments occurring in the theorem.
-/
open RationalSections RationalSections.LabelHeight
namespace ConcreteF

section
attribute [-instance] Int.instConditionallyCompleteLinearOrder

/-- Check a proposed integral separator. There is no bound on the input
coefficients in this version. -/
def testVector {A : Type*} [Fintype A] [DecidableEq A]
    (d : PsiIndex A → ℕ) (a : PsiIndex A → ℤ) : Bool :=
  decide (Bounds.Signs d a)

/-- Check one vector on all four-partitions and the indicated geometric
degree table. -/
def checkVector (p m : ℕ)
    (a : PsiIndex (Mat (2*(p-1)) m) → ℤ) : Bool :=
  testVector (A := DataMat (2*(p-1)) m) (exactHeight p m) a

/-- Exhaust the finite candidate box of integer vectors given by the
Cramer bound. -/
def checkBox (p m : ℕ) : Bool :=
  exactTests (2*(p-1)) m (exactHeight p m)

theorem testVector_iff {A : Type*} [Fintype A] [DecidableEq A]
    (d : PsiIndex A → ℕ) (a : PsiIndex A → ℤ) :
    testVector d a = true ↔ Bounds.Signs d a :=
  decide_eq_true_iff

theorem checkBox_bounded (p m : ℕ) :
    checkBox p m = true ↔ ∃ a : Bounds.Candidate (DataMat (2*(p-1)) m) m,
      checkVector p m (fun T => (a T).val) = true := by
  rw [checkBox,exactTests_winners]
  exact exists_congr fun _ => (Bounds.mem_winners).trans (testVector_iff _ _).symm

theorem checkBox_vectors {p m : ℕ} (hm : 1 ≤ m) (hd : ∀ T, exactHeight p m T ≤ m) :
    checkBox p m = true ↔ ∃ a, checkVector p m a = true := by
  exact (exactSigns_iff (A := DataMat (2*(p-1)) m) hm hd).trans
    (exists_congr fun _ => (testVector_iff _ _).symm)

end

#print axioms checkBox
#print axioms checkBox_bounded
#print axioms checkBox_vectors
end ConcreteF
