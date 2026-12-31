import FRBase

/-!
# Sampling finite sets with replacement

These probabilities are unconditional averages on finite function spaces.
The three independent samples may have different domains. In particular,
two lists of scalars and one point may be drawn to test a line.
-/

open scoped BigOperators Classical
noncomputable section
namespace ConcreteF.Final

section Samples
variable {A : Type*} [Fintype A] [Nonempty A]

omit [Nonempty A] in
private theorem mom_all_eq (P : A → Prop) (N : ℕ) :
    prob (fun f : Fin N → A => ∀ j, P (f j)) = prob P ^ N := by
  have h (f : Fin N → A) :
      flag (∀ j, P (f j)) = ∏ j, flag (P (f j)) := by
    by_cases good : ∀ j, P (f j)
    · rw [flag_true good]
      exact (Finset.prod_eq_one fun j _ => flag_true (good j)).symm
    rw [flag_false good]
    obtain ⟨j,hj⟩ := not_forall.mp good
    exact (Finset.prod_eq_zero (Finset.mem_univ j) (flag_false hj)).symm
  have prod := Fintype.prod_sum (κ := fun _ : Fin N => A) (fun _ a => flag (P a))
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at prod
  simp only [prob, Finset.expect_eq_sum_div_card, Finset.card_univ, h, ← prod,
    Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, div_pow]

theorem mom_prob_compl (P : A → Prop) :
    prob (fun a => ¬ P a) = 1 - prob P := by
  have h (a : A) : flag (¬ P a) = 1 - flag (P a) := by
    by_cases ha : P a <;> simp [ha]
  simp only [prob, h, Finset.expect_sub_distrib, Fintype.expect_const]

theorem mom_hit_prob (P : A → Prop) (N : ℕ) :
    prob (fun f : Fin N → A => ∃ j, P (f j)) = 1 - (1 - prob P) ^ N := by
  have e := mom_prob_compl (fun f : Fin N → A => ∃ j, P (f j))
  simp only [not_exists, mom_all_eq (fun a => ¬ P a), mom_prob_compl P] at e
  linarith

omit [Nonempty A] in
private theorem mom_nn (P : A → Prop) : 0 ≤ prob P :=
  Finset.expect_nonneg (fun _ _ => flag_nn _)

private theorem mom_bern {r : ℝ} {N : ℕ} (hr : 0 ≤ r) (h1 : r ≤ 1)
    (hN : (N : ℝ) * r ≤ 1) :
    (N : ℝ) * r / 2 ≤ 1 - (1-r)^N := by
  have hpow : (1 + (N : ℝ)*r) * (1-r)^N ≤ 1 := by
    have hb := one_add_mul_le_pow (show -2 ≤ r by linarith) N
    calc
      _ ≤ (1+r)^N * (1-r)^N :=
        mul_le_mul_of_nonneg_right hb (pow_nonneg (sub_nonneg.mpr h1) _)
      _ = ((1+r)*(1-r))^N := (mul_pow _ _ _).symm
      _ ≤ 1^N := pow_le_pow_left₀ (mul_nonneg (by linarith) (by linarith))
                      (by nlinarith [sq_nonneg r]) N
      _ = 1 := one_pow _
  have hpos : 0 ≤ 1-(1-r)^N := sub_nonneg.mpr
    (pow_le_one₀ (by linarith) (by linarith))
  nlinarith [mul_nonneg (sub_nonneg.mpr hN) hpos]

/-- A color of volume at most 1/N is hit in a list of length N with
probability at least N times its volume divided by two. -/
theorem mom_hit (P : A → Prop) {N : ℕ} (hN : 0 < N) (hr : prob P ≤ 1 / (N : ℝ)) :
    (N : ℝ) * prob P / 2 ≤ prob (fun f : Fin N → A => ∃ j, P (f j)) := by
  rw [mom_hit_prob]
  apply mom_bern (mom_nn _)
  · exact Finset.expect_le Finset.univ_nonempty (fun _ _ => flag_le _)
  rw [mul_comm]
  exact (le_div_iff₀ (Nat.cast_pos.mpr hN)).mp hr

end Samples

section Three
variable {A B C I : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype I]

theorem mom_prod (P : A → Prop) (Q : B → Prop) (T : C → Prop) :
    (𝔼 x, 𝔼 y, 𝔼 z, flag (P x ∧ Q y ∧ T z)) = prob P * prob Q * prob T := by
  simp only [flag_and, ← Finset.mul_expect, ← Finset.expect_mul, prob, mul_assoc]

theorem mom_swap (w : I → ℝ) (f : A → B → C → I → ℝ) :
    (𝔼 x, 𝔼 y, 𝔼 z, wgt w (f x y z)) = wgt w (fun i => 𝔼 x, 𝔼 y, 𝔼 z, f x y z i) := by
  simp only [wgt, Finset.expect_sum_comm, ← Finset.mul_expect]

variable [Nonempty A] [Nonempty B] [Nonempty C]

/-- The mass bound for each concrete sample implies an upper bound for
the weighted integral of the product of the three hit probabilities. -/
theorem mom_product_bound (w : I → ℝ) (P : I → A → Prop) (Q : I → B → Prop)
    (T : I → C → Prop) {c : ℝ}
    (h : ∀ x y z, mass w (fun i => P i x ∧ Q i y ∧ T i z) ≤ c) :
    wgt w (fun i => prob (P i) * prob (Q i) * prob (T i)) ≤ c := by
  have e := mom_swap w (fun x y z i => flag (P i x ∧ Q i y ∧ T i z))
  simp only [mom_prod] at e
  rw [← e]
  exact Finset.expect_le Finset.univ_nonempty fun x _ =>
    Finset.expect_le Finset.univ_nonempty fun y _ =>
      Finset.expect_le Finset.univ_nonempty fun z _ => h x y z

end Three

#print axioms mom_hit
#print axioms mom_product_bound

end ConcreteF.Final
