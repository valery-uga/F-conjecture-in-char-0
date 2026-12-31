import ExactTestsProposed
import ExactHeight

/-!
# What the finite integer calculation decides

The program in ExactTestsBox computes all entries from p,m. The main
equivalence at the individual input is checkProposed_iff. No evaluation
of the proposed input is made. The geometry below uses exactly the
standard assumptions from the earlier development.
-/

open scoped Classical
open RationalSections RationalSections.LabelHeight RationalSections.Configuration
open ZeroMain
open AlgebraicGeometry
namespace ConcreteF

theorem checkBox_iff {p : ℕ} (hp : p.Prime) (large : 2^816 < p)
    {w : OneField.field p} (hw : IsPrimitiveRoot w (3*p))
    {m : ℕ} (hm : 1 ≤ m) :
    checkBox p m = true ↔ ¬decomposed (powerBox w (2*(p-1)) m) :=
  exactTests_iff hp large hw hm (exactHeight p m) (exactHeight_eq hp large hw m)

theorem checkBox_mono {p : ℕ} (hp : p.Prime) (large : 2^816 < p)
    {w : OneField.field p} (hw : IsPrimitiveRoot w (3*p))
    {m n : ℕ} (hm : 1 ≤ m) (le : m ≤ n) (pass : checkBox p m = true) :
    checkBox p n = true :=
  (checkBox_iff hp large hw (hm.trans le)).mpr
    (Bounds.extend_failure ((checkBox_iff hp large hw hm).mp pass) (powerBox_mono w _ le))

theorem exactHeight_le {p : ℕ} (hp : p.Prime) (large : 2^816 < p)
    {w : OneField.field p} (hw : IsPrimitiveRoot w (3*p))
    (m : ℕ) (T : PsiIndex (Mat (2*(p-1)) m)) :
    exactHeight p m T ≤ m := by
  let e := markEquiv hp large hw m
  obtain ⟨t,rfl⟩ := (Exact.rows e).surjective T
  rw [exactHeight_eq hp large hw]
  have eq := moveLabels_image e (mark w (2*(p-1)) m) (mark_equiv_apply hp large hw m) t
  refine Eq.trans_le (congrArg height eq) ?_
  rw [← powerBox_computed]
  exact Bounds.computed_le (powerBox_poly w _ _) t

theorem checkBox_fixed :
    checkBox primeP radius = true ↔ ¬decomposed fixedLabels :=
  checkBox_iff primeP_prime primeP_large omegaK_primitive size_at_least_one

theorem checkProposed_iff :
    checkProposed = true ↔ ¬decomposed fixedLabels :=
  checkBox_fixed

theorem checkProposed_false :
    checkProposed = false ↔ decomposed fixedLabels :=
  exactTests_fixed_false (exactHeight primeP radius)
    (exactHeight_eq primeP_prime primeP_large omegaK_primitive radius)

theorem checkProposed_minor :
    checkProposed = true ↔ 0 < minorTotal fixedLabels :=
  checkProposed_iff.trans (minor_pos_iff fixedLabels).symm

theorem checkProposed_vectors :
    checkProposed = true ↔ ∃ a, checkVector primeP radius a = true :=
  checkBox_vectors size_at_least_one
    (exactHeight_le primeP_prime primeP_large omegaK_primitive radius)

section Geometry
variable {L : Type*} [Field L] [IsAlgClosed L] [CharZero L] {ξ : L}
    (hξ : IsPrimitiveRoot ξ (3*primeP)) (M : Space L Labels) (G : M.StandardFacts)

include hξ
theorem checkProposed_negative (f : M.Curve) (hf : M.Realizes (mark ξ dimD radius) f) :
    checkProposed = true ↔ D M G (M.cycle f) < 0 :=
  checkProposed_iff.trans (fixed_negative_iff hξ M G f hf).symm

theorem checkProposed_zero (f : M.Curve) (hf : M.Realizes (mark ξ dimD radius) f) :
    checkProposed = false ↔ D M G (M.cycle f) = 0 := by
  rw [checkProposed_false,fixed_degree hξ M G f hf,neg_eq_zero,Int.cast_eq_zero]
  exact (minor_zero_iff _).symm

/-- This implication isolates the outstanding positive result of the
integer calculation in its own hypothesis. -/
theorem checkProposed_geometry (yes : checkProposed = true) :
    (∃! f : M.Curve, M.Realizes (mark ξ dimD radius) f) ∧
    ∀ f : M.Curve, M.Realizes (mark ξ dimD radius) f →
      IsClosedImmersion f.val ∧
      (∀ c, 0 ≤ D M G (M.classes.F c)) ∧
      D M G (M.cycle f) < 0 ∧
      (∀ c, 0 ≤ D₁ M G (M.classes.F c)) ∧
      D₁ M G (M.cycle f) = -1 ∧ M.cycle f ∉ M.classes.FCone :=
  fixed_from_obstruction hξ M G (checkProposed_iff.mp yes)

end Geometry

#print axioms checkBox_iff
#print axioms checkBox_mono
#print axioms checkProposed_iff
#print axioms checkProposed_false
#print axioms checkProposed_minor
#print axioms checkProposed_vectors
#print axioms checkProposed_negative
#print axioms checkProposed_zero
#print axioms checkProposed_geometry

end ConcreteF
