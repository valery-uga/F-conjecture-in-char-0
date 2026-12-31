import FRDrawLaw
import FRDrawPole

/-!
# Sampling a pole

Conditioned on the other two slopes with unit difference, the pole is
an affine permutation of the first slope. This gives a density bound for
any nonnegative test on the whole ring and hence a bound for every first
residue, including those specified through a different quotient map.
-/
open scoped Classical Matrix BigOperators
open RationalSections.Rooted RationalSections.Blocks.IntegralHesse
noncomputable section
namespace ConcreteF.Final

variable {R : Type*} [CommRing R] [Fintype R]
variable {A : Type*} [Fintype A] {X : A → Hesse → Pt R}

private theorem affine_pole_bound (f : R → ℝ) (nn : ∀ r, 0 ≤ f r) (y z : Pt R) :
    (𝔼 x : Pt R, flag (IsUnit (z.1 - y.1)) * f (poleAt x y z)) ≤ 𝔼 r, f r := by
  by_cases u : IsUnit (z.1 - y.1)
  · rw [expect_prod]
    simp only [flag_true u, one_mul, poleAt, Fintype.expect_const]
    let g := fun a : R => 1 - (a-y.1) * Ring.inverse (z.1-y.1)
    have inj : Function.Injective g := by
      intro a b h
      exact sub_left_inj.mp (u.ringInverse.mul_right_cancel (sub_right_inj.mp h))
    exact (expect_eq_of_injective g inj f).le
  · simp only [flag_false u, zero_mul, Fintype.expect_const]
    exact Finset.expect_nonneg (fun r _ => nn r)

theorem DrawLaw.pole_test (law : DrawLaw X)
    (slopes : ∀ a i j, i ≠ j → IsUnit ((X a j).1 - (X a i).1))
    {i j k : Hesse} (g : general i j k) (f : R → ℝ) (nn : ∀ r, 0 ≤ f r) :
    (𝔼 a, f (poleAt (X a i) (X a j) (X a k))) ≤ 2 * 𝔼 r, f r := by
  let H := fun x y z : Pt R => flag (IsUnit (z.1 - y.1)) * f (poleAt x y z)
  have hn : ∀ x y z, 0 ≤ H x y z := fun _ _ _ => mul_nonneg (flag_nn _) (nn _)
  have eq (a : A) : H (X a i) (X a j) (X a k) = f (poleAt (X a i) (X a j) (X a k)) := by
    unfold H
    rw [flag_true (slopes a j k g.2.2.1), one_mul]
  have h := law.triple _ _ _ g H hn
  simp only [eq] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  calc
    _ ≤ 𝔼 x, 𝔼 y, 𝔼 z, H x y z := by
      exact expect_mono fun x => expect_mono fun y => expect_mono fun z =>
        mul_le_of_le_one_left (hn x y z) (flag_le _)
    _ ≤ 𝔼 r, f r := by
      rw [expect_swap]
      apply Finset.expect_le Finset.univ_nonempty
      intro y _
      rw [expect_swap]
      exact Finset.expect_le Finset.univ_nonempty fun z _ => affine_pole_bound f nn y z

theorem DrawLaw.pole_rate (law : DrawLaw X)
    (slopes : ∀ a i j, i ≠ j → IsUnit ((X a j).1 - (X a i).1))
    {i j k : Hesse} (g : general i j k) (b : R) :
    prob (fun a => ¬IsUnit (poleAt (X a i) (X a j) (X a k) - b)) ≤
    2 * nonunitRate R := by
  have eq := expect_eq_of_injective (fun a => a-b) (fun _ _ e => sub_left_inj.mp e)
    (fun t => flag (¬IsUnit t))
  exact (law.pole_test slopes g (fun r => flag (¬IsUnit (r-b))) (fun _ => flag_nn _)).trans_eq
    (congrArg (fun x : ℝ => 2*x) eq)

theorem DrawLaw.pole_residue {B : Type*} [CommRing B] [Nontrivial B]
    (law : DrawLaw X) (slopes : ∀ a i j, i ≠ j → IsUnit ((X a j).1 - (X a i).1))
    {i j k : Hesse} (g : general i j k) (π : R →+* B) (b : B) :
    prob (fun a => π (poleAt (X a i) (X a j) (X a k)) = b) ≤ 2 * nonunitRate R := by
  by_cases h : ∃ t, π t = b
  · obtain ⟨t,rfl⟩ := h
    refine le_trans ?_ (law.pole_rate slopes g t)
    apply prob_mono
    intro a e u
    apply (u.map π).ne_zero
    rw [map_sub, e, sub_self]
  · refine le_trans ?_ (law.pole_rate slopes g 0)
    exact prob_mono (fun _ e => (h ⟨_,e⟩).elim)

theorem draw_pole_rate {ζ : R} (hz : ζ^2 + ζ + 1 = 0) (small : 2^16 * nonunitRate R ≤ 1)
    {i j k : Hesse} (g : general i j k) (b : R) :
    prob (fun M : DrawMatrices ζ =>
      ¬ IsUnit (poleAt (drawPt ζ M.val i) (drawPt ζ M.val j) (drawPt ζ M.val k) - b)) ≤
      2 * nonunitRate R :=
  (drawLaw hz small).pole_rate (fun M => M.property.2.2) g b

#print axioms DrawLaw.pole_residue
#print axioms draw_pole_rate
end ConcreteF.Final
