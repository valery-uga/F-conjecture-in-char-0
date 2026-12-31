import StarsVarianceCore

/-!
# Bounding the weighted row count by a pair of witnesses

Y records the incidence of the two other active colors on the line.
When that happens, the line rule makes the count X of the target color
zero. On the support of the cutoff W the predicted probability of this
incidence is at least a². This supplies a variance lower bound. The
one-row and two-row tests give the upper bound in StarsVarianceCore.
-/
open scoped BigOperators Classical
open ConcreteF.Final ConcreteF.TriEnergy
noncomputable section
namespace ConcreteF.Row

variable {A B H : Type*} [Fintype A] [Fintype B] [Fintype H]

theorem lower_variance {w : B → ℝ} (hw : ∀ t, 0 ≤ w t) {q : A → ℝ} (hq : IsLaw q)
    (p : H → B → ℝ) (X : A → H → B → ℝ) {W : B → ℝ}
    (hW : ∀ t, W t ∈ Set.Icc (0:ℝ) 1) {a : ℝ}
    (Y : A → B → ℝ) (P : B → ℝ) (hY : ∀ s t, Y s t ∈ Set.Icc (0:ℝ) 1)
    (col : ∀ s t, 0 < w t → 0 < Y s t → ∀ i, X s i t = 0)
    (zero : ∀ t, 0 < W t → a^2 ≤ P t) :
    a^2 * wgt w (fun t => W t * (∑ i, p i t)^2) ≤
    wgt w (fun t => W t * wgt q (fun s => ((∑ i, X s i t) - ∑ i, p i t)^2)) +
    wgt w (fun t => W t * (P t - wgt q (fun s => Y s t)) * (∑ i, p i t)^2) := by
  rw [← mul_wgt, ← wgt_add]
  apply Finset.sum_le_sum
  intro t _
  rcases (hw t).eq_or_lt with h|h
  · rw [← h,zero_mul,zero_mul]
  apply mul_le_mul_of_nonneg_left _ h.le
  rcases (hW t).1.eq_or_lt with z|z
  · simp only [← z, zero_mul, mul_zero, add_zero, le_refl]
  let u := ∑ i, p i t
  have van : wgt q (fun s => Y s t) * u^2 ≤
      wgt q (fun s => ((∑ i, X s i t) - u)^2) := by
    rw [← wgt_mul]
    refine wgt_mono hq.nn (fun s => ?_)
    rcases (hY s t).1.eq_or_lt with g|g
    · rw [← g, zero_mul]
      exact sq_nonneg _
    rw [Finset.sum_eq_zero (fun i _ => col s t h g i), zero_sub, neg_sq]
    exact mul_le_of_le_one_left (sq_nonneg _) (hY s t).2
  have v := mul_le_mul_of_nonneg_left van z.le
  have lo := mul_le_mul_of_nonneg_right (zero t z) (mul_nonneg z.le (sq_nonneg u))
  change a^2 * (W t * u^2) ≤ W t * _ + W t * _ * u^2
  linarith only [v,lo]

/-- Only the displayed weighted linear estimates are necessary.
Pair tests may incur three times the error of a single test. -/
theorem variance_count_weighted
    (w : B → ℝ) (hw : ∀ t, 0 ≤ w t) (sub : ∑ t, w t ≤ 1)
    (q : A → ℝ) (hq : IsLaw q) (p : H → B → ℝ) (X : A → H → B → ℝ)
    (hX : ∀ s i t, X s i t = 0 ∨ X s i t = 1)
    (W : B → ℝ) (hW : ∀ t, W t ∈ Set.Icc (0:ℝ) 1)
    {a e : ℝ} (ha : a ∈ Set.Ioc (0:ℝ) 1) (he : 0 ≤ e)
    (small : 100*(Fintype.card H:ℝ)^2*e ≤ 1)
    (diag : ∀ i, wgt w (fun t => W t * (wgt q (fun s => X s i t) - p i t)) ≤ e)
    (single : ∀ i j, wgt w (fun t =>
      W t * p j t * (p i t - wgt q (fun s => X s i t))) ≤ e)
    (pair : ∀ i j, i ≠ j → wgt w (fun t =>
      W t * (wgt q (fun s => X s i t * X s j t) - p i t * p j t)) ≤ 3*e)
    (Y : A → B → ℝ) (P : B → ℝ) (hY : ∀ s t, Y s t ∈ Set.Icc (0:ℝ) 1)
    (col : ∀ s t, 0 < w t → 0 < Y s t → ∀ i, X s i t = 0)
    (zero : ∀ t, 0 < W t → a^2 ≤ P t)
    (yo : wgt w (fun t => W t * (P t - wgt q (fun s => Y s t)) * (∑ i, p i t)^2) ≤
      3*(Fintype.card H:ℝ)^2*e) :
    wgt w (fun t => W t * ∑ i, p i t) ≤ 2 / a^2 := by
  have lo := lower_variance hw hq p X hW Y P hY col zero
  have up := upper_variance hw hq hX hW he diag single pair
  have all := lo.trans (add_le_add up yo)
  apply variance_to_count ha (le_refl 1) (weighted_cauchy w hw sub W hW (fun t => ∑ i, p i t))
  linarith only [all, small, mul_nonneg (sq_nonneg (Fintype.card H:ℝ)) he]

private theorem weight_diff_le (x : ℝ) {c : ℝ} (hc : c ∈ Set.Icc (0:ℝ) 1) :
    c*x ≤ |x| :=
  (mul_le_mul_of_nonneg_left (le_abs_self _) hc.1).trans
    (mul_le_of_le_one_left (abs_nonneg _) hc.2)

/-- L¹ hypotheses on the single and joint frequencies suffice for every
cutoff function W supported where the missing-color test has level a². -/
theorem variance_count
    (w : B → ℝ) (hw : ∀ t, 0 ≤ w t) (sub : ∑ t, w t ≤ 1)
    (q : A → ℝ) (hq : IsLaw q) (p : H → B → ℝ) (X : A → H → B → ℝ)
    (hX : ∀ s i t, X s i t = 0 ∨ X s i t = 1) (hp : ∀ i t, p i t ∈ Set.Icc (0:ℝ) 1)
    (W : B → ℝ) (hW : ∀ t, W t ∈ Set.Icc (0:ℝ) 1)
    {a e : ℝ} (ha : a ∈ Set.Ioc (0:ℝ) 1) (he : 0 ≤ e)
    (small : 100*(Fintype.card H:ℝ)^2*e ≤ 1)
    (single : ∀ i, wgt w (fun t => |wgt q (fun s => X s i t) - p i t|) ≤ e)
    (pair : ∀ i j, i ≠ j →
      wgt w (fun t => |wgt q (fun s => X s i t * X s j t) - p i t * p j t|) ≤ 2*e)
    (Y : A → B → ℝ) (P : B → ℝ) (hY : ∀ s t, Y s t ∈ Set.Icc (0:ℝ) 1)
    (col : ∀ s t, 0 < w t → 0 < Y s t → ∀ i, X s i t = 0)
    (zero : ∀ t, 0 < W t → a^2 ≤ P t)
    (yo : wgt w (fun t => |wgt q (fun s => Y s t) - P t|) ≤ 2*e) :
    wgt w (fun t => W t * ∑ i, p i t) ≤ 2 / a^2 := by
  refine variance_count_weighted w hw sub q hq p X hX W hW ha he small ?_ ?_ ?_ Y P hY col zero ?_
  · intro i
    exact (wgt_mono hw (fun t => weight_diff_le _ (hW t))).trans (single i)
  · intro i j
    refine le_trans ?_ (single i)
    refine wgt_mono hw (fun t => ?_)
    rw [abs_sub_comm]
    exact weight_diff_le _ ⟨mul_nonneg (hW t).1 (hp j t).1,
      mul_le_one₀ (hW t).2 (hp j t).1 (hp j t).2⟩
  · intro i j ne
    exact (wgt_mono hw (fun t => weight_diff_le _ (hW t))).trans
      ((pair i j ne).trans (by linarith only [he]))
  · let n : ℝ := Fintype.card H
    have up (t : B) : (∑ i, p i t)^2 ≤ n^2 := by
      refine pow_le_pow_left₀ (Finset.sum_nonneg (fun i _ => (hp i t).1)) ?_ _
      have step := Finset.sum_le_sum (s := Finset.univ) fun i _ => (hp i t).2
      simpa only [Finset.sum_const, Finset.card_univ,nsmul_eq_mul, mul_one,n] using step
    refine le_trans ?_ ((mul_le_mul_of_nonneg_right yo (sq_nonneg n)).trans
      (show 2*e*n^2 ≤ 3*n^2*e by nlinarith only [mul_nonneg (sq_nonneg n) he]))
    rw [← wgt_mul]
    refine wgt_mono hw (fun t => ?_)
    rw [abs_sub_comm]
    exact mul_le_mul (weight_diff_le _ (hW t)) (up t) (sq_nonneg _) (abs_nonneg _)

#print axioms variance_to_count
#print axioms lower_variance
#print axioms variance_count_weighted
#print axioms variance_count
end ConcreteF.Row
