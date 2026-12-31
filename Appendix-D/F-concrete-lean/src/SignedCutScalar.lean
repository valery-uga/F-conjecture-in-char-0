import SignedCutMoments

/-!
# A random cut separates a diffuse signed sum

The probability lower bound is that of equation (9) in Note I.
All the averages are uniform on 2^n configurations. We expand through
degree eight, then use the elementary quadratic form of Cauchy–Schwarz
with a fixed coefficient in the last step.
-/

open scoped Classical BigOperators
open ConcreteF.Final
noncomputable section
namespace ConcreteF.TriEnergy

variable {S : Type*} [Fintype S]

def splitGood (a : S → ℝ) (r : ℝ) (A : Cut S) :=
  r ≤ |cutSum a A| ∧ r ≤ |cutSum a (complementCut A)|

namespace Signs

def energy (a : S → ℝ) (s : ℝ) (A : Cut S) := (value a Finset.univ A ^ 2 - s^2)^2

theorem fourth_sum (a : S → ℝ) {s : ℝ} (h : ∀ i, |a i| < s/8) :
    (∑ i, a i ^ 4) ≤ (s/8)^2 * varSum a Finset.univ := by
  rw [varSum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have q := pow_le_pow_left₀ (abs_nonneg (a i)) (h i).le 2
  rw [sq_abs] at q
  exact (show a i ^ 4 = a i ^ 2 * a i ^ 2 by ring).trans_le
    (mul_le_mul_of_nonneg_right q (sq_nonneg _))

theorem energy_lb (a : S → ℝ) {s : ℝ} (h : ∀ i, |a i| < s/8) :
    (varSum a Finset.univ + s^2)^2 / 4 ≤ 𝔼 A, energy a s A := by
  have eq : (𝔼 A, energy a s A) =
      moment a Finset.univ 4 - 2*s^2 * moment a Finset.univ 2 + s^4 := by
    rw [moment, moment, ← Fintype.expect_const (ι := Cut S) (s ^ 4), Finset.mul_expect,
      ← Finset.expect_sub_distrib, ← Finset.expect_add_distrib]
    apply Finset.expect_congr rfl
    intro A _
    unfold energy
    ring
  rw [eq,mom4,mom2]
  have h1 := fourth_sum a h
  have h2 := sq_nonneg (2*varSum a Finset.univ - s^2)
  have h3 := sq_nonneg (varSum a Finset.univ)
  have h4 : 0 ≤ s^4 := by positivity
  linarith only [h1,h2,h3,h4]

theorem energy_sq (a : S → ℝ) (s : ℝ) :
    (𝔼 A, energy a s A ^ 2) ≤ 105 * (varSum a Finset.univ + s^2)^4 := by
  have h : (𝔼 A, energy a s A ^ 2) ≤
      moment a Finset.univ 8 + 6*s^4 * moment a Finset.univ 4 + s^8 := by
    rw [moment, moment, ← Fintype.expect_const (ι := Cut S) (s ^ 8), Finset.mul_expect,
      ← Finset.expect_add_distrib, ← Finset.expect_add_distrib]
    apply expect_mono
    intro A
    unfold energy
    set x := value a Finset.univ A
    have q : 0 ≤ 4 * x^6 * s^2 + 4 * x^2 * s^6 := by positivity
    linarith only [q]
  have h4 := mul_le_mul_of_nonneg_left (mom4_le a Finset.univ) (show 0 ≤ 6*s^4 by positivity)
  have h8 := mom8_le a Finset.univ
  have v := var_nn a Finset.univ
  let V := varSum a Finset.univ
  have hv : 0 ≤ V := v
  have q : 0 ≤ 420 * V^3 * s^2 + 612 * V^2 * s^4 + 420 * V * s^6 + 104 * s^8 := by
    positivity
  unfold V at q
  linarith only [q,h,h4,h8]

private theorem cut_small {l r s : ℝ} (hs : 0 < s) (hl : |l| < s/16) (sum : l+r=s) :
    ((l-r)^2 - s^2)^2 ≤ (s^2)^2 / 8 := by
  have hr : |r| ≤ 17*s/16 := by
    rw [show r = s-l by linarith]
    have t := abs_sub s l
    rw [abs_of_pos hs] at t
    linarith
  have u := mul_le_mul hl.le hr (abs_nonneg _) (by positivity)
  rw [← abs_mul] at u
  have b := pow_le_pow_left₀ (abs_nonneg _) u 2
  rw [sq_abs] at b
  calc
    _ = 16 * (l*r)^2 := by rw [← sum]; ring
    _ ≤ _ := by linarith only [b,show 0 ≤ s^4 by positivity]

theorem energy_small (a : S → ℝ) {s : ℝ} (hs : 0 < s) (sum : ∑ i, a i = s)
    {A : Cut S} (small : ¬ splitGood a (s/16) A) :
    energy a s A ≤ (varSum a Finset.univ + s^2)^2 / 8 := by
  have le := le_add_of_nonneg_left (var_nn a Finset.univ) (a := s^2)
  apply le_trans _ (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (sq_nonneg s) le 2) (by norm_num : (0:ℝ) ≤ 8))
  rw [energy, value_cut]
  have e := (cut_complement a A).trans sum
  unfold splitGood at small
  by_cases h : s / 16 ≤ |cutSum a A|
  · have m : |cutSum a (complementCut A)| < s / 16 :=
      lt_of_not_ge fun t => small ⟨h,t⟩
    rw [sub_sq_comm (cutSum a A) (cutSum a (complementCut A))]
    exact cut_small hs m ((add_comm _ _).trans e)
  exact cut_small hs (lt_of_not_ge h) e

theorem tail {I : Type*} [Fintype I] [Nonempty I] (W : I → ℝ) (P : I → Prop)
    {D : ℝ} (pd : 0 < D)
    (m₁ : D^2/4 ≤ 𝔼 i, W i) (m₂ : (𝔼 i, W i ^ 2) ≤ 105*D^4)
    (small : ∀ i, ¬P i → W i ≤ D^2 / 8) :
    1/6720 ≤ prob P := by
  have h : 1680*D^2 * (𝔼 i, W i) ≤
      210*D^4 + (𝔼 i, W i^2) + 705600*D^4 * prob P := by
    rw [prob, ← Fintype.expect_const (ι := I) (210*D^4), Finset.mul_expect,
      Finset.mul_expect, ← Finset.expect_add_distrib, ← Finset.expect_add_distrib]
    apply expect_mono
    intro i
    by_cases hi : P i
    · rw [flag_true hi]
      linarith only [sq_nonneg (W i - 840*D^2), show 0 ≤ D^4 by positivity]
    rw [flag_false hi]
    linarith only [mul_le_mul_of_nonneg_left (small i hi) (sq_nonneg D), sq_nonneg (W i)]
  apply le_of_mul_le_mul_right _ (show 0 < D^4 by positivity)
  linarith only [h,m₂,mul_le_mul_of_nonneg_left m₁ (sq_nonneg D)]

end Signs
open Signs

/-- Both parts of a random cut give substantial sums with absolute probability
at least 1/6720, regardless of the number of indices and their signs. -/
theorem signed_cut (a : S → ℝ) {s : ℝ} (sum : ∑ i, a i = s)
    (hs : 0 < s) (small : ∀ i, |a i| < s/8) :
    1/6720 ≤ prob (splitGood a (s/16)) :=
  tail (energy a s) _ (add_pos_of_nonneg_of_pos (var_nn a Finset.univ) (sq_pos_of_pos hs))
    (energy_lb a small) (energy_sq a s) (fun _ hp => energy_small a hs sum hp)

#print axioms signed_cut
end ConcreteF.TriEnergy
