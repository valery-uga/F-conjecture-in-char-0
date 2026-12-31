import MarksBudgetPoly
import MarksBudgetScale

/-!
# A bounded-depth rational test fits inside an explicitly bounded power box

The depth bound is the only resource counted here. Even a test using every
rational expression of depth ≤ d on 0, 1, t and w fits simultaneously after
one common change of target coordinate. The ground bound P(d) is the one
from the article. The argument does not use an obstruction or a search.
-/

open scoped Classical Polynomial
open RationalSections RationalSections.Configuration RationalSections.LabelHeight
noncomputable section
namespace ConcreteF

variable {K : Type*} [Field K] {w : K} {D t m d : ℕ}

namespace Budget

/-- A second growth parameter j counts the operation depth so far. -/
theorem scale_at (r : Reduction w D) (hD : D ≤ 2*d)
    (hd : 100 ≤ d) (j : ℕ) : Scale w D (T d j) :=
  ⟨r,mult_le_T hD hd j,T_ge hd j⟩

theorem op_pair (r : Reduction w D) (hD : D ≤ 2*d) (hd : 100 ≤ d) (j : ℕ) :
    ∀ x ∈ opSet w j, Pair w D (T d j) x := by
  induction j with
  | zero => exact fun _ hx => Pair.initial (scale_at r hD hd 0) hx
  | succ j ih =>
    intro x hx
    have sc := scale_at r hD hd j
    rw [T_succ]
    rcases mem_opSet_succ.mp hx with hx |
      ⟨u,hu,v,hv,rfl⟩ | ⟨u,hu,v,hv,rfl⟩ | ⟨u,hu,v,hv,rfl⟩ | ⟨u,hu,v,hv,rfl⟩
    · exact (ih _ hx).mono (Nat.le_self_pow (by decide) _)
    · exact (ih u hu).add (ih v hv) sc
    · exact (ih u hu).sub (ih v hv) sc
    · exact (ih u hu).mul (ih v hv) sc
    · exact (ih u hu).div (ih v hv) sc

/-- For a set of at most t ratios, use the product of the t or fewer
denominators. For the mark i replace just the factor at i by its
numerator. This also treats zero numerators without cancellation. -/
theorem pack (s : Finset (RatFunc K)) (sc : Scale w D t)
    (hs : s.card ≤ t) (pairs : ∀ x ∈ s, Pair w D t x)
    (hd : t*t ≤ m) (hb : (t^5)^t ≤ m) :
    ∃ u : RatFunc K, u ≠ 0 ∧ ∀ x ∈ s, u*x ∈ powerBox w D m := by
  have rep : ∀ i : ↥s, ∃ A B : K[X], Small w D t t A ∧ Small w D t t B ∧
      B ≠ 0 ∧ liftP K A = liftP K B * i.val :=
    fun i => pairs i.val i.property
  choose A B hA hB hne eq using rep
  let I := (Finset.univ : Finset ↥s)
  have hI : I.card ≤ t := by simpa [I] using hs
  have hn : ∏ i ∈ I, B i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hne i
  refine ⟨liftP K (∏ i ∈ I, B i),RatFunc.algebraMap_ne_zero hn,?_⟩
  intro x hx
  let i : ↥s := ⟨x,hx⟩
  let F := fun j : ↥s => if j = i then A j else B j
  have hF : ∀ j ∈ I, Small w D t t (F j) := by
    intro j _
    unfold F
    split
    · exact hA j
    · exact hB j
  have hp := Small.prod sc hI hF
  have ht := sc.large
  have hm := hp.bound ((Nat.mul_le_mul_right _ hI).trans hd)
    ((Nat.pow_le_pow_right (pow_pos (show 0 < t by omega) _) hI).trans hb)
  have hprod : ∏ j ∈ I.erase i, F j = ∏ j ∈ I.erase i, B j := by
    exact Finset.prod_congr rfl (fun j hj => if_neg (Finset.mem_erase.mp hj).1)
  have e : liftP K (∏ j ∈ I, F j) = liftP K (∏ j ∈ I, B j) * x := by
    have hi : i ∈ I := Finset.mem_univ _
    rw [← I.prod_erase_mul F hi,← I.prod_erase_mul B hi,hprod,
      show F i = A i from if_pos rfl,map_mul,map_mul,eq i,mul_assoc]
  rw [← e]
  exact coeffBound_iff.mp hm

end Budget

open Budget

theorem opSet_packed {p : ℕ} (hp : p.Prime) (hmod : p % 3 = 1)
    (hw : IsPrimitiveRoot w (3*p)) (hp' : p ≤ d) (hmin : 100 ≤ d) :
    ∃ u : RatFunc K, u ≠ 0 ∧
      ∀ x ∈ opSet w d, u*x ∈ powerBox w (2*(p-1)) (ExplicitCurve.P d) := by
  have h2 := hp.two_le
  have h3 : 3 < p := by omega
  have r : Reduction w (2*(p-1)) :=
    ⟨by omega,last_power h3 hmod hw⟩
  have hD : 2*(p-1) ≤ 2*d := by omega
  exact Budget.pack _ (scale_at r hD hmin d) (card_le_T w hmin)
    (op_pair r hD hmin d) (degree_le_P hmin) (product_le_P hmin)

/-- Every decomposition of the polynomial marks induces a decomposition
of the entire depth-d rational closure when the radius is at least P(d). -/
theorem opSet_restrict {p : ℕ} (hp : p.Prime) (hmod : p % 3 = 1)
    (hw : IsPrimitiveRoot w (3*p)) (hp' : p ≤ d) (hmin : 100 ≤ d)
    (hm : ExplicitCurve.P d ≤ m) (de : decomposed (powerBox w (2*(p-1)) m)) :
    decomposed (opSet w d) := by
  obtain ⟨u,hu,hit⟩ := opSet_packed hp hmod hw hp' hmin
  exact Bounds.decomposition_iff.mpr (scalable_test hu
    (fun x hx => powerBox_mono w _ hm (hit x hx)) de)

theorem opSet_transfer {p : ℕ} (hp : p.Prime) (hmod : p % 3 = 1)
    (hw : IsPrimitiveRoot w (3*p)) (hp' : p ≤ d) (hmin : 100 ≤ d)
    (hm : ExplicitCurve.P d ≤ m) {s : Finset (RatFunc K)} (inc : s ⊆ opSet w d)
    (bad : ¬decomposed s) : ¬decomposed (powerBox w (2*(p-1)) m) :=
  fun de => Bounds.extend_failure bad inc (opSet_restrict hp hmod hw hp' hmin hm de)

#print axioms opSet_packed
#print axioms opSet_restrict
#print axioms opSet_transfer

end ConcreteF
