import FRLineGraph

/-!
# The third and fourth alternatives in the finite Hesse calculation

Apply the density bound for a retained ordered triple before averaging
over an arbitrary weighted family of colorings.
-/
open scoped Classical BigOperators
open RationalSections.Rooted RationalSections.Blocks.IntegralHesse
noncomputable section
namespace ConcreteF.Final

variable {R : Type*} [CommRing R] [Fintype R] {I A : Type*} [Fintype I] [Fintype A]
variable {X : A → Hesse → Pt R} (draw : DrawLaw X) {u v t : Hesse} (g : general u v t)

namespace LineInternal

include draw g in
theorem triple_line_bound (χ : Coloring R) (P : Pt R → Pt R → Prop) :
    prob (fun a => χ (X a u) = 1 ∧ χ (X a v) = 2 ∧ χ (X a t) = 3 ∧
      P (X a u) (X a v)) ≤
    2 * ((𝔼 x : Pt R, 𝔼 y : Pt R, flag (χ x = 1 ∧ χ y = 2 ∧ prim (y-x) ∧ P x y)) *
      area χ 3) := by
  have h := draw.triple _ _ _ g
    (fun x y z => flag (χ x = 1 ∧ χ y = 2 ∧ χ z = 3 ∧ P x y))
    (fun _ _ _ => flag_nn _)
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [Finset.expect_mul]
  refine expect_mono (fun x => ?_)
  rw [Finset.expect_mul]
  refine expect_mono (fun y => ?_)
  unfold area prob
  rw [Finset.mul_expect]
  refine expect_mono (fun z => ?_)
  rw [← flag_and, ← flag_and]
  exact flag_mono fun h => ⟨⟨h.2.1,h.2.2.1,h.1.1,h.2.2.2.2⟩,h.2.2.2.1⟩

include draw g in
theorem case3_point (χ : Coloring R) {η θ : ℝ} (hη : 0 < η) (hθ : 0 ≤ θ)
    (hR : nonunitRate R ≤ 1/2) :
    prob (fun a =>
      χ (X a u) = 1 ∧ χ (X a v) = 2 ∧ χ (X a t) = 3 ∧ η ≤ area χ 2 ∧
      share χ (X a u) (X a v - X a u) 2 ≤ θ) ≤
      (4*θ/η) * (area χ 1 * area χ 2 * area χ 3) := by
  have h1 : 0 ≤ area χ 1 := prob_nn _
  have h2 : 0 ≤ area χ 2 := prob_nn _
  have h3 : 0 ≤ area χ 3 := prob_nn _
  by_cases h : η ≤ area χ 2
  · simp only [h,true_and]
    refine (triple_line_bound draw g χ (fun x y => share χ x (y-x) 2 ≤ θ)).trans ?_
    have hy := mul_le_mul_of_nonneg_right (line_rotation_le χ hθ hR) h3
    refine (mul_le_mul_of_nonneg_left hy (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    calc
      _ = (4*θ/η) * (area χ 1 * η * area χ 3) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h h1) h3) (by positivity)
  · have nn : 0 ≤ (4*θ/η) * (area χ 1 * area χ 2 * area χ 3) := by positivity
    simpa only [prob,h,false_and,and_false,flag,if_false,Fintype.expect_eq_sum_div_card,
      Finset.sum_const_zero,zero_div] using nn

end LineInternal

open LineInternal

include draw g in
/-- Case 3. No division by the number of places or of residue classes occurs. -/
theorem line_case3 (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (χ : I → Coloring R)
    {η θ : ℝ} (hη : 0 < η) (hθ : 0 ≤ θ) (hR : nonunitRate R ≤ 1/2) :
    wgt w (fun i => prob fun a =>
      let x := X a u
      let y := X a v
      let z := X a t
      χ i x = 1 ∧ χ i y = 2 ∧ χ i z = 3 ∧ η ≤ area (χ i) 2 ∧ share (χ i) x (y-x) 2 ≤ θ)
      ≤ (4*θ/η) * wgt w (fun i => area (χ i) 1 * area (χ i) 2 * area (χ i) 3) := by
  rw [← mul_wgt]
  exact wgt_mono hw fun i => case3_point draw g (χ i) hη hθ hR

include draw g in
/-- Case 4. The two permitted coordinates for a primitive difference give
the factor two in (5). The placement law contributes a second factor two. -/
theorem line_case4 (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (χ : I → Coloring R)
    {θ L : ℝ} (hl : ∀ x u : Pt R, wgt w (fun i =>
      flag (share (χ i) x u 1 ≤ θ ∧ share (χ i) x u 2 ≤ θ) *
        share (χ i) x u 1 * share (χ i) x u 2 * area (χ i) 3) ≤ L) :
    wgt w (fun i => prob fun a =>
      let x := X a u
      let y := X a v
      let z := X a t
      χ i x = 1 ∧ χ i y = 2 ∧ χ i z = 3 ∧
      share (χ i) x (y-x) 1 ≤ θ ∧ share (χ i) x (y-x) 2 ≤ θ) ≤ 4*L := by
  have h (i : I) := triple_line_bound draw g (χ i)
    (fun x y => share (χ i) x (y-x) 1 ≤ θ ∧ share (χ i) x (y-x) 2 ≤ θ)
  refine (wgt_mono hw h).trans ?_
  rw [mul_wgt]
  exact (mul_le_mul_of_nonneg_left (line_primitive_le w hw χ hl) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by ring)

#print axioms line_case3
#print axioms line_case4
end ConcreteF.Final
