import FRAvg

/-!
# Uniform rotations on an affine line over a finite ring

The unit test for the line direction is unnecessary for this rotation.
Even for a nonprimitive direction the parameter is sampled with its
original multiplicities, and multiplying it by a unit preserves its law.
-/
open scoped Classical BigOperators
open Finset
noncomputable section
namespace ConcreteF.Final

variable {R : Type*} [CommRing R] [Fintype R]

namespace LineInternal

theorem upper {α : Type*} [Fintype α] [Nonempty α] {f : α → ℝ} {c : ℝ}
    (h : ∀ i, f i ≤ c) : (𝔼 i, f i) ≤ c :=
  (Finset.expect_le_expect (s := Finset.univ) (g := fun _ => c) (fun i _ => h i)).trans_eq
    (Fintype.expect_const _)

theorem share_reparam (χ : Coloring R) (x u : Pt R) (a : R) {r : R} (hr : IsUnit r)
    (j : Fin 4) :
    share χ (linePt x u a) (r • u) j = share χ x u j := by
  have hi : Function.Injective (fun s : R => a+s*r) := by
    intro s t h
    exact hr.mul_right_cancel (add_left_cancel h)
  simpa only [share, prob, linePt, add_smul, smul_smul, add_assoc] using
    expect_eq_of_injective (fun s : R => a+s*r) hi (fun s => flag (χ (linePt x u s) = j))

theorem share_scale (χ : Coloring R) (x u : Pt R) {r : R} (hr : IsUnit r) (j : Fin 4) :
    share χ x (r • u) j = share χ x u j := by
  simpa [linePt] using share_reparam χ x u 0 hr j

theorem share_pair (χ : Coloring R) (x u : Pt R) {a b : R} (h : IsUnit (b-a)) (j : Fin 4) :
    share χ (linePt x u a) (linePt x u b - linePt x u a) j = share χ x u j := by
  have e : linePt x u b - linePt x u a = (b-a) • u := by
    rw [linePt, linePt, add_sub_add_left_eq_sub, sub_smul]
  rw [e, share_reparam χ x u a h j]

end LineInternal

open LineInternal

theorem share_symm (χ : Coloring R) (x y : Pt R) (j : Fin 4) :
    share χ x (y-x) j = share χ y (x-y) j := by
  simpa [linePt, neg_sub] using
    (share_reparam χ x (y-x) 1 (isUnit_one (M := R)).neg j).symm

namespace LineInternal

theorem unit_fraction (hR : nonunitRate R ≤ 1/2) : 1/2 ≤ 𝔼 r : R, flag (IsUnit r) := by
  have t : (𝔼 r : R, flag (IsUnit r)) + nonunitRate R = 1 := by
    unfold nonunitRate prob
    rw [← Finset.expect_add_distrib]
    refine Eq.trans ?_ (Fintype.expect_const (ι := R) 1)
    exact expect_congr rfl fun r _ => by by_cases h : IsUnit r <;> simp [flag,h]
  linarith

theorem radial_estimate (χ : Coloring R) (x : Pt R) (j : Fin 4)
    {θ : ℝ} (hθ : 0 ≤ θ) (hR : nonunitRate R ≤ 1/2) :
    (𝔼 y : Pt R, flag (χ y = j ∧ share χ x (y-x) j ≤ θ)) ≤ 2*θ := by
  let f (y : Pt R) := flag (χ y = j ∧ share χ x (y-x) j ≤ θ)
  have hf (y : Pt R) : 0 ≤ f y := flag_nn _
  let u (r : R) := flag (IsUnit r)
  have hi (r : R) (hr : IsUnit r) :
      Function.Injective (fun y : Pt R => linePt x (y-x) r) := by
    intro y z he
    have subeq : y-x = z-x := hr.smul_left_cancel.mp (add_left_cancel he)
    simpa using congrArg (fun a => a+x) subeq
  have he (r : R) : u r * (𝔼 y, f y) =
      𝔼 y : Pt R, u r * f (linePt x (y-x) r) := by
    rw [← Finset.mul_expect]
    by_cases hr : IsUnit r
    · rw [expect_eq_of_injective _ (hi r hr) f]
    · simp [u,flag,hr]
  have hy (y : Pt R) : (𝔼 r : R, u r * f (linePt x (y-x) r)) ≤ θ := by
    have e (r : R) : u r * f (linePt x (y-x) r) ≤
        flag (χ (linePt x (y-x) r) = j ∧ share χ x (y-x) j ≤ θ) := by
      by_cases hr : IsUnit r
      · have heq : linePt x (y-x) r - x = r • (y-x) := by simp [linePt]
        rw [show u r = 1 by simp [u,hr], one_mul]
        unfold f
        rw [heq, share_scale χ x (y-x) hr]
      · rw [show u r = 0 by simp [u,hr], zero_mul]
        exact flag_nn _
    refine (Finset.expect_le_expect (s := Finset.univ) (fun r _ => e r)).trans ?_
    by_cases hc : share χ x (y-x) j ≤ θ
    · simpa only [hc,and_true] using (show
        (𝔼 r : R, flag (χ (linePt x (y-x) r) = j)) ≤ θ from hc)
    · simp [hc,hθ]
  have hf0 : 0 ≤ 𝔼 y : Pt R, f y := expect_nonneg fun y _ => hf y
  have hz : (1/2) * (𝔼 y, f y) ≤ θ := calc
    (1/2) * (𝔼 y, f y) ≤ (𝔼 r, u r) * (𝔼 y, f y) :=
      mul_le_mul_of_nonneg_right (unit_fraction hR) hf0
    _ = 𝔼 r, u r * (𝔼 y, f y) := Finset.expect_mul _ _ _
    _ = 𝔼 r : R, 𝔼 y : Pt R, u r * f (linePt x (y-x) r) :=
      expect_congr rfl (fun r _ => he r)
    _ = 𝔼 y : Pt R, 𝔼 r : R, u r * f (linePt x (y-x) r) := expect_comm _ _ _
    _ ≤ θ := upper hy
  change (𝔼 y, f y) ≤ 2*θ
  linarith only [hz]

end LineInternal

/-- Case 3 before drawing the third point and applying the placement density. -/
theorem line_rotation_le (χ : Coloring R) {θ : ℝ} (hθ : 0 ≤ θ) (hR : nonunitRate R ≤ 1/2) :
    (𝔼 x : Pt R, 𝔼 y : Pt R, flag (χ x=1 ∧ χ y=2 ∧ prim (y-x) ∧ share χ x (y-x) 2 ≤ θ)) ≤
      2*θ*area χ 1 := by
  unfold area prob
  rw [Finset.mul_expect]
  apply expect_le_expect
  intro x _
  by_cases hx : χ x = 1
  · rw [flag_true hx, mul_one]
    refine le_trans ?_ (radial_estimate χ x 2 hθ hR)
    exact expect_le_expect fun y _ => flag_mono fun h => ⟨h.2.1,h.2.2.2⟩
  · simp [hx,flag]

#print axioms line_rotation_le
#print axioms share_symm
end ConcreteF.Final
