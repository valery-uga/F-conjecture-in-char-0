import FRMixAffine

/-!
# Exact mean, variance and lower-tail bounds for the affine mixing test

Equation (7) of Note T. Each probability uses the whole ring. In particular
the exceptional probability is bounded by the proportion of nonunits in
the ring, with no restriction on its cardinality or quotient depth.
-/
open scoped Classical BigOperators
noncomputable section
namespace ConcreteF.Final

variable {R : Type*} [CommRing R] [Fintype R]

def mixCount (S T : R → Prop) (b r : R) := prob (fun s => S s ∧ T (b + r*s))

private def mixBit (S T : R → Prop) (z : R × R) (s : R) : ℝ :=
  flag (S s ∧ T (z.1 + z.2*s))

private theorem mixBit_avg (S T : R → Prop) (s : R) :
    (𝔼 z, mixBit S T z s) = flag (S s) * prob T := by
  simp only [mixBit, flag_and, ← Finset.mul_expect]
  rw [expect_prod]
  exact congrArg ((flag (S s)) * ·) (affine_mean (fun x => flag (T x)) s)

private theorem mixBit_pair (S T : R → Prop) (s t : R) :
    (𝔼 z, mixBit S T z s * mixBit S T z t) ≤
      (flag (S s) * prob T) * (flag (S t) * prob T) + flag (¬ IsUnit (s - t)) := by
  by_cases good : IsUnit (s-t)
  · have ind := affine_pair (fun x => flag (T x)) (fun y => flag (T y)) good
    rw [flag_false (not_not_intro good), add_zero, expect_prod]
    simp only [mixBit, flag_and, mul_mul_mul_comm (flag (S s)) _ (flag (S t)),
      ← Finset.mul_expect]
    rw [ind]
    exact le_rfl
  rw [flag_true good]
  have nn := mul_nonneg (mul_nonneg (flag_nn (S s)) (prob_nn T))
    (mul_nonneg (flag_nn (S t)) (prob_nn T))
  refine le_trans ?_ (le_add_of_nonneg_left nn)
  apply Finset.expect_le Finset.univ_nonempty
  intro z _
  exact mul_le_one₀ (flag_le _) (flag_nn _) (flag_le _)

theorem mix_mean_prod (S T : R → Prop) :
    (𝔼 z : R × R, mixCount S T z.1 z.2) = prob S * prob T := by
  change (𝔼 z, 𝔼 s, mixBit S T z s) = _
  rw [expect_swap]
  simp only [mixBit_avg, ← Finset.expect_mul]
  rfl

theorem mix_mean (S T : R → Prop) :
    (𝔼 b, 𝔼 r, mixCount S T b r) = prob S * prob T := by
  rw [← expect_prod']
  exact mix_mean_prod S T

theorem mix_second (S T : R → Prop) :
    (𝔼 z : R × R, (mixCount S T z.1 z.2)^2) ≤ (prob S * prob T)^2 + nonunitRate R := by
  change (𝔼 z, (𝔼 s, mixBit S T z s)^2) ≤ _
  rw [expect_sq_expand]
  refine le_trans (expect_mono fun s => expect_mono fun t => mixBit_pair S T s t) ?_
  simp only [Finset.expect_add_distrib, nonunit_pair]
  have eq : (𝔼 s, flag (S s) * prob T) = prob S * prob T :=
    (Finset.expect_mul _ _ _).symm
  rw [← Fintype.expect_mul_expect, eq, sq]

theorem mix_variance_prod (S T : R → Prop) :
    (𝔼 z : R × R, (mixCount S T z.1 z.2 - prob S * prob T)^2) ≤ nonunitRate R := by
  rw [expect_variance _ _ (mix_mean_prod S T), sub_le_iff_le_add, add_comm]
  exact mix_second S T

theorem mix_variance (S T : R → Prop) :
    (𝔼 b : R, 𝔼 r : R, (mixCount S T b r - prob S * prob T)^2) ≤ nonunitRate R := by
  rw [← expect_prod']
  exact mix_variance_prod S T

theorem mix_tail_prod (S T : R → Prop) {h : ℝ}
    (ph : 0 < h) (hs : h ≤ prob S) (ht : h ≤ prob T) :
    prob (fun z : R × R =>
      prob (fun s : R => S s ∧ T (z.1 + z.2*s)) < h^2 / 2) ≤ 4 * nonunitRate R / h^4 := by
  have lb : h^2 ≤ prob S * prob T := by
    rw [sq]
    exact mul_le_mul hs ht ph.le (prob_nn _)
  exact expect_tail_of_variance _ ph lb (mix_variance_prod S T)

theorem mix_tail (S T : R → Prop) {h : ℝ}
    (ph : 0 < h) (hs : h ≤ prob S) (ht : h ≤ prob T) :
    (𝔼 b : R, 𝔼 r : R, flag (prob (fun s : R => S s ∧ T (b + r*s)) < h^2 / 2)) ≤
      4 * nonunitRate R / h^4 := by
  rw [← expect_prod']
  exact mix_tail_prod S T ph hs ht

#print axioms mix_mean
#print axioms mix_variance
#print axioms mix_tail_prod
#print axioms mix_tail
end ConcreteF.Final
