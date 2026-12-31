import FROddDefs
import FRAvg

/-!
# Aggregation of the period term

After fixing a coloring, a list of residues works simultaneously for all
the admissible poles, including those that depend on other places.
Consequently a sum over the set of places introduces no extra factor.
-/
open scoped Classical BigOperators
noncomputable section
namespace ConcreteF.Final

variable {A I V Z : Type*} [Fintype A] [Fintype I] [Fintype V]

theorem bounded_alternatives (P : A → Prop) (test : A → Z → Prop)
    {b : ℝ} (rate : ∀ z, prob (fun a => test a z) ≤ b)
    (T : Finset Z) (covers : ∀ a, P a → ∃ z ∈ T, test a z) :
    prob P ≤ T.card * b := by
  calc
    prob P ≤ 𝔼 a, ∑ z ∈ T, flag (test a z) := by
      unfold prob
      apply expect_mono
      intro a
      by_cases h : P a
      · obtain ⟨z,hz,e⟩ := covers a h
        rw [flag_true h,← flag_true e]
        exact Finset.single_le_sum (f := fun z => flag (test a z))
          (fun _ _ => flag_nn _) hz
      rw [flag_false h]
      exact Finset.sum_nonneg fun _ _ => flag_nn _
    _ = ∑ z ∈ T, prob (fun a => test a z) := Finset.expect_sum_comm _ _ _
    _ ≤ ∑ _z ∈ T, b := Finset.sum_le_sum fun _ _ => rate _
    _ = T.card * b := by rw [Finset.sum_const,nsmul_eq_mul]

/-- Only the exceptional colorings and the number of allowed residues matter.
The finite set of residues is allowed to depend on the coloring. -/
theorem residue_mass_bound [Nonempty A]
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (exception : I → Prop)
    (pass : I → A → Prop) (test : A → Z → Prop)
    {b N : ℝ} (hb : 0 ≤ b) (hN : 0 ≤ N)
    (rate : ∀ z, prob (fun a => test a z) ≤ b)
    (cap : ∀ i, 0 < w i → ¬ exception i →
      ∃ T : Finset Z, (T.card : ℝ) ≤ N ∧ ∀ a, pass i a → ∃ z ∈ T, test a z) :
    (𝔼 a, mass w (fun i => pass i a)) ≤ mass w exception + (∑ i, w i) * (N*b) := by
  rw [← mass_expect]
  unfold wgt mass
  rw [Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rcases (hw i).eq_or_lt with h|h
  · simp only [←h,zero_mul,add_zero,le_refl]
  by_cases hi : exception i
  · rw [flag_true hi,mul_one]
    exact (mul_le_of_le_one_right h.le (prob_le_one _)).trans
      (le_add_of_nonneg_right (mul_nonneg h.le (mul_nonneg hN hb)))
  rw [flag_false hi,mul_zero,zero_add]
  obtain ⟨T,ht,hc⟩ := cap i h hi
  exact mul_le_mul_of_nonneg_left
    ((bounded_alternatives (pass i) test rate T hc).trans
      (mul_le_mul_of_nonneg_right ht hb)) h.le

def poleScore (w : V → I → ℝ) (pass : V → TripleIndex → I → A → Prop) (a : A) : ℝ :=
  ∑ v, ∑ t, mass (w v) (fun i => pass v t i a)

structure PoleControl {V I A : Type*} [Fintype V] [Fintype I] [Fintype A]
    (Z : V → Type*) (w : V → I → ℝ) (pass : V → TripleIndex → I → A → Prop)
    (test : ∀ v, TripleIndex → A → Z v → Prop) (exception : V → I → Prop) : Prop where
  nn : ∀ v i, 0 ≤ w v i
  total : (∑ v, ∑ i, w v i) ≤ 1
  exc : (∑ v, mass (w v) (exception v)) ≤ 198/(2^24:ℝ)
  rate : ∀ v t z, prob (fun a => test v t a z) ≤ 2/(2^816:ℝ)
  cap : ∀ v i, 0 < w v i → ¬exception v i →
    ∃ T : Finset (Z v), (T.card : ℝ) ≤ 2^24 ∧
      ∀ t a, pass v t i a → ∃ z ∈ T, test v t a z

set_option exponentiation.threshold 2048 in
theorem pole_aggregate [Nonempty A] {Z : V → Type*} {w : V → I → ℝ}
    {pass : V → TripleIndex → I → A → Prop}
    {test : ∀ v, TripleIndex → A → Z v → Prop} {exception : V → I → Prop}
    (h : PoleControl Z w pass test exception) :
    (𝔼 a, poleScore w pass a) < 6/1000 := by
  have per (v : V) (t : TripleIndex) :
      (𝔼 a, mass (w v) (fun i => pass v t i a)) ≤
        mass (w v) (exception v) + (∑ i, w v i) * (2^24*(2/2^816)) := by
    apply residue_mass_bound (w v) (h.nn v) (exception v) (pass v t) (test v t)
      (by positivity) (by positivity) (h.rate v t)
    intro i hi n
    obtain ⟨T,ht,pr⟩ := h.cap v i hi n
    exact ⟨T,ht,pr t⟩
  unfold poleScore
  simp only [Finset.expect_sum_comm]
  rw [Finset.sum_comm]
  have one (t : TripleIndex) :
      (∑ v, 𝔼 a, mass (w v) (fun i => pass v t i a)) ≤
        198/2^24 + 1 * (2^24*(2/2^816)) := by
    apply (Finset.sum_le_sum (s := Finset.univ) (fun v _ => per v t)).trans
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    exact add_le_add h.exc (mul_le_mul_of_nonneg_right h.total (by positivity))
  apply lt_of_le_of_lt (Finset.sum_le_sum (s := Finset.univ) (fun t _ => one t))
  rw [Finset.sum_const,Finset.card_univ,number_of_triples,nsmul_eq_mul]
  norm_num

/- The two estimates must be made for the very same list of tests. -/
set_option exponentiation.threshold 2048 in
theorem incompatible_bounds [Nonempty A]
    (s t : A → ℝ)
    (per : ∀ a, 4 ≤ 1 + s a + t a + 9/(2^900:ℝ))
    (first : (𝔼 a, s a) ≤ 42/100) (second : (𝔼 a, t a) < 6/1000) : False := by
  have h : (𝔼 _ : A, (4:ℝ)) ≤ 𝔼 a, (1 + s a + t a + 9/(2^900:ℝ)) :=
    expect_mono per
  simp only [Finset.expect_add_distrib,Fintype.expect_const] at h
  have e : (9:ℝ)/2^900 < 1/1000 := by norm_num
  linarith only [e, h, first, second]

#print axioms bounded_alternatives
#print axioms residue_mass_bound
#print axioms pole_aggregate
#print axioms incompatible_bounds

end ConcreteF.Final
