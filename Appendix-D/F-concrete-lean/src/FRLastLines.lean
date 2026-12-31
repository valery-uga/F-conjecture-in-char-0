import FRAvg
import FRLastBase

/-! # Averaging the last two points of the second mixed direction

For each fixed x,y, the share of color 0 along xz can be measured by
the line parameter s. Parametrize z by its two coordinates i,ρ in
the basis y-x,v. Extending the ρ-sum from units to all of R bounds
the answer by a product of line shares. -/
open scoped Classical BigOperators
noncomputable section
namespace ConcreteF.Final.Last

variable {R : Type*} [CommRing R] [Fintype R]

def joint (χ : Coloring R) (x u : Pt R) : ℝ :=
  𝔼 z : Pt R, flag (basis (z-x) u) * (flag (χ z = 3) * share χ x (z-x) 0)

theorem joint_le (χ : Coloring R) (x u v : Pt R) (huv : basis u v) :
    joint χ x u ≤ 𝔼 i : R, share χ x (v + i • u) 3 * share χ x (v + i • u) 0 := by
  let g := fun q : R × R =>
    flag (χ (linePt x (v + q.1 • u) q.2) = 3) * share χ x (v + q.1 • u) 0
  have hn : ∀ q, 0 ≤ g q := fun q => mul_nonneg (flag_nn _) (prob_nn _)
  calc
    joint χ x u = 𝔼 z : Pt R, flag (basis (z-x) u) * g (parameters x u v z) := by
      apply Finset.expect_congr rfl
      intro z _
      by_cases hb : basis (z-x) u
      · let q := parameters x u v z
        have e : IsUnit q.2 ∧ linePt x (v + q.1 • u) q.2 = z :=
          parameters_spec huv hb
        have e' : z - x = q.2 • (v + q.1 • u) := by
          rw [← e.2]
          exact add_sub_cancel_left _ _
        apply congrArg (fun t : ℝ => flag (basis (z-x) u) * t)
        change flag (χ z = 3) * share χ x (z-x) 0 =
          flag (χ (linePt x (v + q.1 • u) q.2) = 3) * share χ x (v + q.1 • u) 0
        rw [e.2,e',share_scale _ _ _ _ e.1]
      · rw [flag_false hb,zero_mul,zero_mul]
    _ ≤ 𝔼 q, g q :=
      expect_le_of_injOn rfl _ _ (parameters_injective huv x) g hn
    _ = _ := by
      rw [expect_prod]
      apply Finset.expect_congr rfl
      intro i _
      exact (Finset.expect_mul _ (fun r => flag (χ (linePt x (v+i•u) r) = 3))
        (share χ x (v+i•u) 0)).symm

theorem pointwise (a d h : ℝ) (a0 : 0 ≤ a) (a1 : a ≤ 1) (d0 : 0 ≤ d)
    (d1 : d ≤ 1) (h0 : 0 ≤ h) :
    d * a ≤ h + flag (h ≤ a ∧ h ≤ d) := by
  by_cases both : h ≤ a ∧ h ≤ d
  · rw [flag_true both]
    exact ((mul_le_of_le_one_right d0 a1).trans d1).trans (le_add_of_nonneg_left h0)
  rw [flag_false both, add_zero]
  by_cases low : h ≤ a
  · exact (mul_le_of_le_one_right d0 a1).trans (le_of_not_ge fun e => both ⟨low,e⟩)
  · exact (mul_le_of_le_one_left a0 d1).trans (le_of_not_ge low)

theorem joint_small (χ : Coloring R) (x u v : Pt R) (huv : basis u v)
    {h : ℝ} (h0 : 0 ≤ h)
    (hx : χ x = 1) (ha : h ≤ share χ x u 0) (hc : h ≤ share χ x u 2)
    (nb : ¬bad χ x u v h) : joint χ x u ≤ 2*h := by
  let P := fun i : R => h ≤ share χ x (v + i • u) 0 ∧ h ≤ share χ x (v + i • u) 3
  have small : prob P ≤ h := le_of_not_ge fun e => nb ⟨hx,ha,hc,e⟩
  refine (joint_le χ x u v huv).trans ?_
  calc
    _ ≤ 𝔼 i : R, (h + flag (P i)) := expect_mono fun _ =>
      pointwise _ _ h (prob_nn _) (prob_le_one _) (prob_nn _) (prob_le_one _) h0
    _ = h + prob P := by rw [Finset.expect_add_distrib,Fintype.expect_const]; rfl
    _ ≤ 2*h := by rw [two_mul]; exact add_le_add le_rfl small

/-- The exact summand from the draw inequality in the order x,z,y. -/
def observed (χ : Coloring R) (θ η : ℝ) (x y z : Pt R) (s : R) :=
  flag (prim (z-x) ∧ prim (y-x) ∧ basis (z-x) (y-x)) *
    flag (lastCase χ x y z (linePt x (z-x) s) θ η)

def contribution (χ : Coloring R) (θ η : ℝ) (x y : Pt R) :=
  𝔼 z, 𝔼 s, observed χ θ η x y z s

theorem contribution_le (χ : Coloring R) (θ η : ℝ) (x y : Pt R) :
    contribution χ θ η x y ≤ joint χ x (y-x) := by
  apply expect_mono
  intro z
  change _ ≤ flag (basis (z-x) (y-x)) *
    (flag (χ z = 3) * 𝔼 s, flag (χ (linePt x (z-x) s) = 0))
  rw [Finset.mul_expect, Finset.mul_expect]
  apply expect_mono
  intro s
  unfold observed
  rw [← flag_and, ← flag_and, ← flag_and]
  exact flag_mono fun e => ⟨e.1.2.2,e.2.2.2.1,e.2.2.2.2.1⟩

theorem contribution_le_one (χ : Coloring R) (θ η : ℝ) (x y : Pt R) :
    contribution χ θ η x y ≤ 1 := by
  apply Finset.expect_le Finset.univ_nonempty
  intro z _
  apply Finset.expect_le Finset.univ_nonempty
  intro s _
  unfold observed
  rw [← flag_and]
  exact flag_le _

def eligible (χ : Coloring R) (θ η : ℝ) (x y : Pt R) : Prop :=
  prim (y-x) ∧ χ x = 1 ∧ χ y = 2 ∧ θ ≤ share χ x (y-x) 0 ∧
    θ ≤ share χ x (y-x) 2 ∧ η ≤ area χ 3

theorem contribution_zero {χ : Coloring R} {θ η : ℝ} {x y : Pt R}
    (hn : ¬eligible χ θ η x y) : contribution χ θ η x y = 0 := by
  have h (z : Pt R) (s : R) : observed χ θ η x y z s = 0 := by
    unfold observed
    rw [← flag_and]
    exact flag_false fun e => hn ⟨e.1.2.1,e.2.1,e.2.2.1,e.2.2.2.2.2.2.1,
      e.2.2.2.2.2.1,e.2.2.2.2.2.2.2⟩
  simp only [contribution,h,Fintype.expect_const]

def excess (χ : Coloring R) (h : ℝ) (x y : Pt R) : Prop :=
  prim (y-x) ∧ bad χ x (y-x) (complement (y-x)) h

theorem contribution_split (χ : Coloring R) {h θ η : ℝ} (h0 : 0 ≤ h) (hθ : h ≤ θ)
    (hη : 0 < η) (x y : Pt R) :
    contribution χ θ η x y ≤
      (2*h/η) * (flag (χ x = 1) * flag (χ y = 2) * area χ 3) + flag (excess χ h x y) := by
  have pos : 0 ≤ 2*h/η := div_nonneg (mul_nonneg (by norm_num) h0) hη.le
  have nn : 0 ≤ (2*h/η) * (flag (χ x = 1) * flag (χ y = 2) * area χ 3) :=
    mul_nonneg pos (mul_nonneg (mul_nonneg (flag_nn _) (flag_nn _)) (prob_nn _))
  by_cases he : eligible χ θ η x y
  · obtain ⟨hu,hx,hy,ha,hc,hd⟩ := he
    by_cases hb : bad χ x (y-x) (complement (y-x)) h
    · rw [flag_true (show excess χ h x y from ⟨hu,hb⟩)]
      exact (contribution_le_one χ θ η x y).trans (le_add_of_nonneg_left nn)
    refine (contribution_le χ θ η x y).trans ((joint_small χ x _ _ (complement_basis hu)
      h0 hx (hθ.trans ha) (hθ.trans hc) hb).trans ?_)
    rw [flag_true hx, flag_true hy, one_mul, one_mul]
    exact (calc
      2*h = 2*h/η*η := (div_mul_cancel₀ _ hη.ne').symm
      _ ≤ 2*h/η * area χ 3 := mul_le_mul_of_nonneg_left hd pos
      _ ≤ _ := le_add_of_nonneg_right (flag_nn _))
  rw [contribution_zero he]
  exact add_nonneg nn (flag_nn _)

#print axioms joint_le
#print axioms contribution_split

end ConcreteF.Final.Last
