import FRDrawChart
import FRAvg

/-!
# A lower bound on the fraction of admissible matrices

We may afford to test each ordered general triple separately. Its three
raw images are independent by the change of coordinates in FRDrawChart.
Three invertible last coordinates, one invertible slope difference and
one invertible area determinant suffice for that test. Each failure costs
at most the rate of nonunits. This avoids counting a general linear group.
-/

open scoped Classical Matrix BigOperators
open RationalSections.Rooted RationalSections.Blocks.IntegralHesse
noncomputable section
namespace ConcreteF.Final
namespace Chart

variable {R : Type*} [CommRing R] {ζ : R}

def good (p : Data R) : Prop :=
  let x := p.1
  let y := p.2.1
  let z := p.2.2.1
  let d := p.2.2.2
  IsUnit d.1 ∧ IsUnit d.2.1 ∧ IsUnit d.2.2 ∧ IsUnit (y.1 - x.1) ∧ basis (y-x) (z-x)

theorem good_conditions {M : Mat3 R} {i j k : Hesse} (g : good (coords ζ i j k M)) :
    IsUnit M.det ∧ IsUnit ((M *ᵥ hcol ζ i) 2) ∧
      IsUnit ((drawPt ζ M j).1 - (drawPt ζ M i).1) := by
  simp only [good, coords] at g
  obtain ⟨a,b,c,r,t⟩ := g
  simp only [patch, if_pos a, if_pos b, if_pos c] at r t
  exact ⟨det_unit_of_basis a b c t,a,r⟩

theorem retained_of_triples {M : Mat3 R}
    (h : ∀ i j k, general i j k → good (coords ζ i j k M)) : retained ζ M := by
  have pairs (i j : Hesse) (ij : i ≠ j) :
      IsUnit M.det ∧ IsUnit ((M *ᵥ hcol ζ i) 2) ∧
        IsUnit ((drawPt ζ M j).1 - (drawPt ζ M i).1) := by
    obtain ⟨k,g⟩ := third i j ij
    exact good_conditions (h i j k g)
  refine ⟨(pairs (0,0) (0,1) (by decide)).1, fun i => ?_, fun i j ij => (pairs i j ij).2.2⟩
  obtain ⟨j,hj⟩ := exists_ne i
  exact (pairs i j hj.symm).2.1

variable [Fintype R]

theorem missed_inter {A : Type*} [Fintype A] (P Q : A → Prop) :
    prob (fun x => ¬(P x ∧ Q x)) ≤
    prob (fun x => ¬P x) + prob (fun x => P x ∧ ¬Q x) := by
  refine le_trans ?_ (prob_union_le _ _)
  exact prob_mono (fun x h => or_iff_not_imp_left.mpr fun a =>
    ⟨not_not.mp a,fun b => h ⟨not_not.mp a,b⟩⟩)

theorem missed_and {A : Type*} [Fintype A] (P Q : A → Prop) :
    prob (fun x => ¬(P x ∧ Q x)) ≤ prob (fun x => ¬P x) + prob (fun x => ¬Q x) := by
  refine (missed_inter P Q).trans (add_le_add le_rfl ?_)
  exact prob_mono (fun _ h => h.2)

theorem slope_cost (x : Pt R) :
    (𝔼 y : Pt R, flag (¬IsUnit (y.1 - x.1))) = nonunitRate R := by
  rw [expect_prod]
  simp only [Fintype.expect_const]
  exact expect_eq_of_injective (fun r => r-x.1) (fun _ _ e => sub_left_inj.mp e)
    (fun t => flag (¬IsUnit t))

theorem area_cost (x y : Pt R) :
    (𝔼 z : Pt R, flag (IsUnit (y.1 - x.1) ∧ ¬basis (y-x) (z-x))) ≤ nonunitRate R := by
  by_cases h : IsUnit (y.1 - x.1)
  · rw [expect_prod]
    apply Finset.expect_le Finset.univ_nonempty
    intro a _
    let p := fun t : R => det2 (y-x) ((a,t)-x)
    have inj : Function.Injective p := by
      intro r s e
      change (y.1-x.1) * (r-x.2) - (y.2-x.2) * (a-x.1) =
        (y.1-x.1) * (s-x.2) - (y.2-x.2) * (a-x.1) at e
      exact sub_left_inj.mp (h.mul_left_cancel (sub_left_inj.mp e))
    simp only [h,true_and,basis]
    exact (expect_eq_of_injective p inj (fun t => flag (¬IsUnit t))).le
  · have w : 0 ≤ nonunitRate R := prob_nn _
    simp only [h, false_and, flag_false (id : ¬False), Fintype.expect_const]
    exact w

theorem missed_good (R : Type*) [CommRing R] [Fintype R] :
    prob (fun p : Data R => ¬good p) ≤ 5 * nonunitRate R := by
  let U := fun p : Data R => IsUnit (p.2.2.2.1)
  let V := fun p : Data R => IsUnit (p.2.2.2.2.1)
  let W := fun p : Data R => IsUnit (p.2.2.2.2.2)
  let H := fun p : Data R => IsUnit (p.2.1.1 - p.1.1)
  let B := fun p : Data R => basis (p.2.1-p.1) (p.2.2.1-p.1)
  have pU : prob (fun p => ¬U p) = nonunitRate R := by
    simp only [U, prob, Data, expect_prod, Fintype.expect_const]
    rfl
  have pV : prob (fun p => ¬V p) = nonunitRate R := by
    simp only [V, prob, Data, expect_prod, Fintype.expect_const]
    rfl
  have pW : prob (fun p => ¬W p) = nonunitRate R := by
    simp only [W, prob, Data, expect_prod, Fintype.expect_const]
    rfl
  have pH : prob (fun p => ¬H p) = nonunitRate R := by
    unfold prob
    rw [expect_prod]
    conv_rhs => rw [← Fintype.expect_const (ι := Pt R) (nonunitRate R)]
    refine Finset.expect_congr rfl (fun x _ => ?_)
    rw [expect_prod]
    simp only [H,Fintype.expect_const]
    exact slope_cost x
  have pB : prob (fun p => H p ∧ ¬B p) ≤ nonunitRate R := by
    unfold prob
    rw [expect_prod]
    apply Finset.expect_le Finset.univ_nonempty
    intro x _
    rw [expect_prod]
    apply Finset.expect_le Finset.univ_nonempty
    intro y _
    rw [expect_prod]
    simp only [H,B,Fintype.expect_const]
    exact area_cost x y
  have pHB := missed_inter H B
  have pWHB := missed_and W (fun p => H p ∧ B p)
  have pVWHB := missed_and V (fun p => W p ∧ H p ∧ B p)
  have all := missed_and U (fun p => V p ∧ W p ∧ H p ∧ B p)
  change prob (fun p => ¬(U p ∧ V p ∧ W p ∧ H p ∧ B p)) ≤ _
  linarith only [pU,pV,pW,pH,pB,pHB,pWHB,pVWHB,all]

end Chart
end ConcreteF.Final
