import FROddDefs
import FRAvg

/-!
# Direct bounds on cases 1, 2 and 5

In a retained matrix draw the law of any noncollinear triple is
dominated by twice the uniform law on the whole affine plane. A
fourth point required to be on a fixed line has a uniform parameter
in the analogous comparison. These facts need no density assumption
on the set of colorings.
-/
open scoped Classical BigOperators
open RationalSections.Rooted RationalSections.Blocks.IntegralHesse
noncomputable section
namespace ConcreteF.Final.Odd

variable {R : Type*} [CommRing R] [Fintype R]
variable {A I : Type*} [Fintype A] [Fintype I]

def smallCase (χ : Coloring R) (x y z : Pt R) (d : ℝ) :=
  χ x = 1 ∧ χ y = 2 ∧ χ z = 3 ∧ area χ 1 ≤ d ∧ area χ 2 ≤ d ∧ area χ 3 ≤ d

def duplicate (χ : Coloring R) (x y z : Pt R) (d η : ℝ) :=
  χ x = 1 ∧ χ y = 2 ∧ χ z = 1 ∧ area χ 1 ≤ η ∧ d ≤ area χ 3

def firstCase (χ : Coloring R) (x y z t : Pt R) (θ : ℝ) :=
  χ x = 1 ∧ χ y = 2 ∧ χ z = 3 ∧ χ t = 0 ∧ share χ x (y-x) 0 ≤ θ

omit [CommRing R] in
theorem independent (χ : Coloring R) (a b c : Fin 4) :
    (𝔼 x, 𝔼 y, 𝔼 z, flag (χ x = a ∧ χ y = b ∧ χ z = c)) =
      area χ a * area χ b * area χ c := by
  simp only [flag_and, ← Finset.mul_expect, ← Finset.expect_mul, area, prob, mul_assoc]

theorem directTriple {X : A → Hesse → Pt R} (law : DrawLaw X)
    {i j k : Hesse} (gen : general i j k) (χ : Coloring R) (a b c : Fin 4) (Q : Prop) :
    prob (fun s => χ (X s i) = a ∧ χ (X s j) = b ∧ χ (X s k) = c ∧ Q) ≤
      2 * (flag Q * (area χ a * area χ b * area χ c)) := by
  have t := law.triple i j k gen
    (fun x y z => flag (χ x = a ∧ χ y = b ∧ χ z = c ∧ Q)) (fun _ _ _ => flag_nn _)
  refine le_trans t (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [← independent, Finset.mul_expect]
  apply expect_mono
  intro x
  rw [Finset.mul_expect]
  apply expect_mono
  intro y
  rw [Finset.mul_expect]
  apply expect_mono
  intro z
  refine le_trans (mul_le_of_le_one_left (flag_nn _) (flag_le _)) ?_
  rw [← flag_and]
  apply flag_mono
  exact fun h => ⟨h.2.2.2,h.1,h.2.1,h.2.2.1⟩

theorem duplicate_scalar {a b c η d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hη : 0 ≤ η) (hd : 0 < d) :
    2 * (flag (a ≤ η ∧ d ≤ c) * (a*b*a)) ≤ 2*η/d * (a*b*c) := by
  by_cases h : a ≤ η ∧ d ≤ c
  · rw [flag_true h,one_mul,div_mul_eq_mul_div,le_div_iff₀ hd]
    have ad : a*d ≤ η*c := mul_le_mul h.1 h.2 hd.le hη
    calc
      _ = 2*(a*b)*(a*d) := by ring
      _ ≤ 2*(a*b)*(η*c) := mul_le_mul_of_nonneg_left ad (by positivity)
      _ = _ := by ring
  rw [flag_false h,zero_mul,mul_zero]
  positivity

/-- Integrate the charge for a small-density coloring. -/
theorem small_bound {X : A → Hesse → Pt R} (law : DrawLaw X)
    {i j k : Hesse} (gen : general i j k) (w : I → ℝ) (hw : ∀ r, 0 ≤ w r)
    (χ : I → Coloring R) (d : ℝ) :
    wgt w (fun r => prob fun a => smallCase (χ r) (X a i) (X a j) (X a k) d) ≤
    2 * wgt w (fun r =>
      flag (area (χ r) 1 ≤ d ∧ area (χ r) 2 ≤ d ∧ area (χ r) 3 ≤ d) *
        (area (χ r) 1 * area (χ r) 2 * area (χ r) 3)) := by
  rw [← mul_wgt]
  exact wgt_mono hw fun r => directTriple law gen (χ r) 1 2 3 _

theorem duplicate_bound {X : A → Hesse → Pt R} (law : DrawLaw X)
    {i j k : Hesse} (gen : general i j k) (w : I → ℝ) (hw : ∀ r, 0 ≤ w r)
    (χ : I → Coloring R) {d η : ℝ} (hd : 0 < d) (hη : 0 ≤ η) :
    wgt w (fun r => prob fun a => duplicate (χ r) (X a i) (X a j) (X a k) d η) ≤
    2*η/d * wgt w (fun r => area (χ r) 1 * area (χ r) 2 * area (χ r) 3) := by
  rw [← mul_wgt]
  apply wgt_mono hw
  intro r
  exact (directTriple law gen (χ r) 1 2 1
    (area (χ r) 1 ≤ η ∧ d ≤ area (χ r) 3)).trans
    (duplicate_scalar (prob_nn _) (prob_nn _) (prob_nn _) hη hd)

theorem first_partner_inner (χ : Coloring R) (x y z : Pt R) {θ : ℝ} (ht : 0 ≤ θ) :
    (𝔼 s, flag (firstCase χ x y z (linePt x (y-x) s) θ)) ≤
     θ * flag (χ x = 1 ∧ χ y = 2 ∧ χ z = 3) := by
  by_cases h : χ x = 1 ∧ χ y = 2 ∧ χ z = 3
  · rw [flag_true h, mul_one]
    by_cases h' : share χ x (y-x) 0 ≤ θ
    · exact le_trans (expect_mono (g := fun s => flag (χ (linePt x (y-x) s) = 0))
        fun _ => flag_mono fun t => t.2.2.2.1) h'
    simpa [firstCase, h'] using ht
  have n (s : R) : ¬ firstCase χ x y z (linePt x (y-x) s) θ :=
    fun t => h ⟨t.1,t.2.1,t.2.2.1⟩
  simp only [flag_false (n _), flag_false h, mul_zero, Fintype.expect_const, le_refl]

theorem first_partner_pointwise {X : A → Hesse → Pt R} (law : DrawLaw X)
    {i j k m : Hesse} (gen : general i j k) (im : i ≠ m) (jm : j ≠ m) (col : ¬general i j m)
    (χ : Coloring R) {θ : ℝ} (ht : 0 ≤ θ) :
    prob (fun a => firstCase χ (X a i) (X a j) (X a k) (X a m) θ) ≤
      4*θ * (area χ 1 * area χ 2 * area χ 3) := by
  have p := law.partner i j k m gen im jm col
    (fun x y z t => flag (firstCase χ x y z t θ)) (fun _ _ _ _ => flag_nn _)
  rw [mul_assoc,← independent]
  refine le_trans p (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [Finset.mul_expect]
  apply expect_mono
  intro x
  rw [Finset.mul_expect]
  apply expect_mono
  intro y
  rw [Finset.mul_expect]
  apply expect_mono
  intro z
  exact le_trans (expect_mono fun _ =>
    mul_le_of_le_one_left (flag_nn _) (flag_le _)) (first_partner_inner χ x y z ht)

theorem first_bound {X : A → Hesse → Pt R} (law : DrawLaw X)
    {i j k m : Hesse} (gen : general i j k) (im : i ≠ m) (jm : j ≠ m) (col : ¬general i j m)
    (w : I → ℝ) (hw : ∀ r, 0 ≤ w r) (χ : I → Coloring R) {θ : ℝ} (ht : 0 ≤ θ) :
    wgt w (fun r => prob fun a => firstCase (χ r) (X a i) (X a j) (X a k) (X a m) θ) ≤
      4*θ * wgt w (fun r => area (χ r) 1 * area (χ r) 2 * area (χ r) 3) := by
  rw [← mul_wgt]
  exact wgt_mono hw fun r => first_partner_pointwise law gen im jm col (χ r) ht

#print axioms small_bound
#print axioms duplicate_bound
#print axioms first_bound
end ConcreteF.Final.Odd
