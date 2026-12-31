import MarksBounds

/-!
# Executable integer search on the coefficient matrices

The search here does not mention rational functions, rational or real
numbers, or polynomial gcds. Its input provides the natural-number
height of each retained subset. The exact candidate bound is supplied
by the finite Cramer inequality in FullProof.lean.
-/

open RationalSections RationalSections.LabelHeight
namespace ConcreteF

section
attribute [-instance] Int.instConditionallyCompleteLinearOrder

/-- An integer comparison for all finite sign requirements. -/
def exactSigns {A : Type*} [Fintype A] [DecidableEq A]
    (m : ℕ) (d : PsiIndex A → ℕ) : Bool :=
  decide (Bounds.winners m d).Nonempty

/-- A definitionally equal spelling with a computable order instance. -/
abbrev DataMat (D m : ℕ) :=
  Fin D → Fin (m+1) → ↥(Finset.Icc (-(m:ℤ)) (m:ℤ))

/-- The search on all matrices with D rows and m+1 columns. -/
def exactTests (D m : ℕ) (d : PsiIndex (Mat D m) → ℕ) : Bool :=
  exactSigns (A := DataMat D m) m d

theorem exactSigns_eq {A : Type*} [Fintype A] [DecidableEq A]
    (m : ℕ) (d : PsiIndex A → ℕ) :
    exactSigns m d = true ↔ (Bounds.winners m d).Nonempty :=
  decide_eq_true_iff

theorem exactSigns_iff {A : Type*} [Fintype A] [DecidableEq A]
    {m : ℕ} (hm : 1 ≤ m) {d : PsiIndex A → ℕ} (hd : ∀ T, d T ≤ m) :
    exactSigns m d = true ↔ ∃ a : PsiIndex A → ℤ, Bounds.Signs d a :=
  (exactSigns_eq _ _).trans (Bounds.winners_iff d hm hd)

end

#print axioms exactSigns
#print axioms exactTests
#print axioms exactSigns_iff

end ConcreteF
