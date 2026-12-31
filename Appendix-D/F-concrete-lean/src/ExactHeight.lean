import ExactHeightData

/-!
# Exact integer heights for the specified matrix family

The executable definition 'exactHeight' in ExactHeightData is a maximum
degree minus a gcd degree. We prove here that the output equals the height
of the given rational sections on every permitted retained subset.
-/
open scoped Polynomial Classical
open Polynomial
open RationalSections RationalSections.LabelHeight RationalSections.Configuration
noncomputable section
namespace ConcreteF
namespace Exact
variable {K : Type*} [Field K] {w : K} {D m p : ℕ}

theorem value_list (w : K) (L : Co) :
    value w L = (L.map (fun t => (t.2 : K) * w ^ t.1)).sum := by
  induction L with
  | nil => rfl
  | cons t L ih => rcases t with ⟨i,a⟩; rw [value,List.map_cons,List.sum_cons,ih]

theorem column_value (w : K) (a : Mat D m) (j : Fin (m+1)) :
    value w (column a j) = ∑ i, ((a i j).val : K) * w ^ i.val := by
  rw [value_list,column,List.map_ofFn,List.sum_ofFn]
  rfl

def matrixPoly (w : K) (a : Mat D m) : K[X] :=
  ∑ j : Fin (m+1), Polynomial.C (∑ i : Fin D, ((a i j).val : K) * w ^ i.val) *
    Polynomial.X ^ j.val

theorem rawPoly_rep (w : K) (a : Mat D m) :
    Represents w m (rawPoly a) (matrixPoly w a) := by
  have deg : (matrixPoly w a).natDegree ≤ m := by
    refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
    apply (natDegree_C_mul_le _ _).trans
    rw [natDegree_X_pow]
    exact Nat.le_of_lt_succ j.isLt
  refine ⟨deg,fun j => ?_⟩
  by_cases h : j < m+1
  · rw [rawPoly,dif_pos h,column_value,matrixPoly,finsetSum_coeff,
      Finset.sum_eq_single_of_mem (⟨j,h⟩ : Fin (m+1)) (Finset.mem_univ _)]
    · rw [coeff_C_mul_X_pow,if_pos rfl]
    · intro k _ ne
      rw [coeff_C_mul_X_pow,if_neg (show j ≠ k.val from fun e => ne (Fin.ext e.symm))]
  · rw [rawPoly,dif_neg h,value,coeff_eq_zero_of_natDegree_lt (by omega)]

theorem rawDiff_rep (w : K) (T : PsiIndex (Mat D m))
    (x : ↥T.val × ↥T.val) :
    Represents w m (rawDiff T x) (matrixPoly w x.1.val - matrixPoly w x.2.val) := by
  have h := rawPoly_rep w x.1.val
  have g := rawPoly_rep w x.2.val
  refine ⟨(natDegree_sub_le _ _).trans (max_le h.degree g.degree), fun j => ?_⟩
  rw [rawDiff,value_sub,h.coeff,g.coeff,coeff_sub]

variable [CharZero K]

theorem Represents.deg {A : Vec} {P : K[X]} (h : Represents w m A P)
    (hp : p.Prime) (hw : IsPrimitiveRoot w (3*p)) :
    rawDeg p m A = P.natDegree := by
  rw [rawDeg,h.size hp hw,sizeP]
  split
  · subst P; simp
  · exact Nat.add_sub_cancel _ _

theorem readHeight_eq {I : Type*} [Fintype I] (hp : p.Prime)
    (hw : IsPrimitiveRoot w (3*p)) (L : List I) (full : ∀ i, i ∈ L)
    (A : I → Vec) (P : I → K[X]) (ok : ∀ i, Represents w m (A i) (P i)) :
    readHeight p m L A =
      Finset.univ.sup (fun i => (P i).natDegree) - (Finset.univ.gcd P).natDegree := by
  obtain ⟨R,hR,div⟩ := gcdAll_spec hp hw L A P ok
  have h₁ : R ∣ Finset.univ.gcd P :=
    Finset.dvd_gcd fun i _ => (div R).mp (dvd_refl _) i (full i)
  have h₂ : Finset.univ.gcd P ∣ R :=
    (div _).mpr fun i _ => Finset.gcd_dvd (Finset.mem_univ i)
  have hdeg : R.natDegree = (Finset.univ.gcd P).natDegree := by
    by_cases hz : R = 0
    · rw [hz] at h₁ ⊢
      rw [zero_dvd_iff.mp h₁]
    exact le_antisymm (natDegree_le_of_dvd h₁ (ne_zero_of_dvd_ne_zero hz h₂))
      (natDegree_le_of_dvd h₂ hz)
  rw [readHeight,hR.deg hp hw,hdeg]
  simp only [fun i => (ok i).deg hp hw]

end Exact

open Exact

set_option exponentiation.threshold 1024 in
/-- Correctness on all rows, simultaneously for every primitive root
in the source cyclotomic field. -/
theorem exactHeight_eq {p : ℕ} (hp : p.Prime) (large : 2^816 < p)
    {w : OneField.field p} (hw : IsPrimitiveRoot w (3*p)) (m : ℕ)
    (T : PsiIndex (Mat (2*(p-1)) m)) :
    exactHeight p m T = height (T.val.image (mark w (2*(p-1)) m)) := by
  let P := @matrixPoly (OneField.field p) _ (2*(p-1)) m w
  have inj : Function.Injective P := fun _ _ h =>
    mark_injective hp large hw m (congrArg (liftP _) h)
  let F := fun i : ↥T.val × ↥T.val => P i.1.val - P i.2.val
  have calcEq := readHeight_eq hp hw (pairs T) (pairs_full T) (rawDiff T) F (rawDiff_rep w T)
  obtain ⟨g,Q,B,ng,e,bez,bound,top⟩ := bezout_degrees inj T (RingHom.id _)
  simp only [Polynomial.map_id] at e
  have h := degree_from_bezout F _ ng e bez bound top
  rw [exactHeight,calcEq,← h,Nat.add_sub_cancel]
  exact degreeOf_differences_eq_height T.val (mark w (2*(p-1)) m)

#print axioms Exact.rawDiff_rep
#print axioms Exact.readHeight_eq
#print axioms exactHeight_eq

end ConcreteF
