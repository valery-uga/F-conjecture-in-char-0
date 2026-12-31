import ExactTestsReindex
import Fixed

/-!
# The executable integer test for an individual polynomial box

The input d is the table of cotangent degrees on the
matrices. The Boolean test itself is defined in ExactTestsData,
without any reference to the truth of cone membership.
-/

open RationalSections RationalSections.LabelHeight RationalSections.Configuration
open ZeroMain
namespace ConcreteF

section
attribute [-instance] Int.instConditionallyCompleteLinearOrder

theorem exactTests_winners (D m : ℕ) (d : PsiIndex (Mat D m) → ℕ) :
    exactTests D m d = true ↔
      (Bounds.winners (A := DataMat D m) m d).Nonempty :=
  exactSigns_eq (A := DataMat D m) _ _

end

open scoped Classical
noncomputable section
namespace Exact

variable {K : Type} [Field K] {D m : ℕ} {s : Finset (RatFunc K)}

/-- A reindexed height table has the same integral sign test. -/
theorem names_iff (hm : 1 ≤ m) (hs : Bounds.PolyList s m)
    (e : ↥s ≃ Mat D m) (y : Mat D m → RatFunc K) (hy : ∀ i, y (e i) = i.val)
    (d : PsiIndex (Mat D m) → ℕ) (hd : ∀ t, d t = height (t.val.image y)) :
    exactTests D m d = true ↔ ¬decomposed s := by
  let e' : ↥s ≃ DataMat D m := e
  have matchHeight (t : PsiIndex ↥s) : d (rows e' t) = Bounds.computed s t := by
    rw [hd,Bounds.computed_eq hs]
    exact congrArg height (moveLabels_image e y hy t)
  rw [exactTests_winners]
  exact (winners_transport e' hm (Bounds.computed_le hs) matchHeight).symm.trans
    (Bounds.exact_test hm hs)

end Exact

theorem exactTests_iff {p : ℕ} (hp : p.Prime) (large : 2^816 < p)
    {w : OneField.field p} (hw : IsPrimitiveRoot w (3*p)) {m : ℕ} (hm : 1 ≤ m)
    (d : PsiIndex (Mat (2*(p-1)) m) → ℕ)
    (hd : ∀ t, d t = height (t.val.image (mark w (2*(p-1)) m))) :
    exactTests (2*(p-1)) m d = true ↔ ¬decomposed (powerBox w (2*(p-1)) m) :=
  Exact.names_iff hm (powerBox_poly w _ _) (markEquiv hp large hw m)
    (mark w _ _) (mark_equiv_apply hp large hw m) d hd

theorem exactTests_fixed_iff (d : PsiIndex Labels → ℕ)
    (hd : ∀ t, d t = height (t.val.image (mark omegaK dimD radius))) :
    exactTests dimD radius d = true ↔ ¬decomposed fixedLabels :=
  exactTests_iff primeP_prime primeP_large omegaK_primitive size_at_least_one d hd

theorem exactTests_fixed_minor (d : PsiIndex Labels → ℕ)
    (hd : ∀ t, d t = height (t.val.image (mark omegaK dimD radius))) :
    exactTests dimD radius d = true ↔ 0 < minorTotal fixedLabels :=
  (exactTests_fixed_iff d hd).trans (minor_pos_iff fixedLabels).symm

theorem exactTests_fixed_false (d : PsiIndex Labels → ℕ)
    (hd : ∀ t, d t = height (t.val.image (mark omegaK dimD radius))) :
    exactTests dimD radius d = false ↔ decomposed fixedLabels := by
  rw [← Bool.not_eq_true,exactTests_fixed_iff d hd,not_not]

#print axioms Exact.names_iff
#print axioms exactTests_iff
#print axioms exactTests_fixed_iff
#print axioms exactTests_fixed_minor
#print axioms exactTests_fixed_false
end
end ConcreteF
