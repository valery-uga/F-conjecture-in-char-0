import FluctuationHorizontal

/-!
# Comparison for requested shifts

When a list of nearby labels gives an empirical estimate and uniformly
retains a prescribed value on a set G up to loss U, the profile is close
to one on G in mean. The comparison tests then control every requested
single displacement. This proves (5) and (6) of Note P from the inputs
of the finite empirical calculation.
-/
open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.TriEnergy
open Finset
noncomputable section
namespace ConcreteF.Fluct

variable {B J : Type*} [Fintype B] [Fintype J]
variable (μ : B → ℝ) (hμ : ∀ b, 0 ≤ μ b) (sub : ∑ b, μ b ≤ 1)

include hμ sub in
theorem restricted_mean {X : B → ℝ} {ε : ℝ} (he : 0 ≤ ε)
    (err : wgt μ (fun b => (X b)^2) ≤ ε^2) (G : B → Prop) :
    wgt μ (fun b => flag (G b) * X b) ≤ ε := by
  let v b := Real.sqrt (μ b)
  have hv (b : B) : v b ^ 2 = μ b := Real.sq_sqrt (hμ b)
  have h := sum_mul_sq_le_sq_mul_sq univ (fun b => v b * flag (G b)) (fun b => v b * X b)
  have h₁ : (∑ b, (v b * flag (G b))^2) ≤ 1 := by
    refine le_trans (sum_le_sum (s := univ) (fun b _ => ?_)) sub
    rw [mul_pow,hv]
    exact mul_le_of_le_one_right (hμ _) (pow_le_one₀ (flag_nn _) (flag_le _))
  have h₂ : (∑ b, (v b * X b)^2) ≤ ε^2 := by
    simp only [mul_pow,hv]
    exact err
  have h₃ : ∀ b, v b * flag (G b) * (v b * X b) = μ b * (flag (G b) * X b) := by
    intro b
    rw [← hv]
    ring
  simp only [h₃] at h
  change (∑ b, μ b * (flag (G b) * X b)) ≤ ε
  have h₄ := h.trans ((mul_le_of_le_one_left
    (sum_nonneg fun _ _ => sq_nonneg _) h₁).trans h₂)
  exact (le_abs_self _).trans ((sq_le_sq.mp h₄).trans_eq (abs_of_nonneg he))

include hμ sub in
theorem empirical_to_mean (G : B → Prop) {q : J → ℝ} (hq : IsLaw q)
    (X : B → J → Prop) {p : B → ℝ} {U ε : ℝ} (he : 0 ≤ ε)
    (h : ∀ j, mass μ (fun b => G b ∧ ¬X b j) ≤ U)
    (emp : wgt μ (fun b => (mass q (X b) - p b)^2) ≤ ε^2) :
    wgt μ (fun b => flag (G b) * (1-p b)) ≤ U + ε := by
  have hX : wgt μ (fun b => flag (G b) * (1-mass q (X b))) ≤ U := by
    simp only [← hq.compl]
    have eq (b : B) : flag (G b) * mass q (fun j => ¬X b j) =
        wgt q (fun j => flag (G b ∧ ¬X b j)) := by
      simp only [flag_and,mul_wgt]
      rfl
    simp only [eq]
    rw [TriEnergy.swap]
    exact hq.le (fun j => h j)
  have add := add_le_add hX
    (restricted_mean μ hμ sub (X := fun b => mass q (X b) - p b) he emp G)
  rw [← wgt_add] at add
  exact le_trans (wgt_mono hμ fun b => by rw [← mul_add]; exact le_of_eq (by ring)) add

include hμ sub in
theorem horizontal_mean (G : B → Prop) {q : J → ℝ} (hq : IsLaw q)
    (X : B → J → Prop) {p : B → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ j, mass μ (fun b => G b ∧ ¬X b j) ≤ 32*a)
    (emp : wgt μ (fun b => (mass q (X b) - p b)^2) ≤ a^2) :
    wgt μ (fun b => flag (G b) * (1-p b)) ≤ 33*a :=
  (empirical_to_mean μ hμ sub G hq X ha h emp).trans_eq (by ring)

include hμ sub in
theorem horizontal_displacement (G : B → Prop) {p : B → ℝ} {a : ℝ} (ha : 0 < a)
    (ha1 : a ≤ 1) (hp : ∀ b, p b ≤ 1)
    (mean : wgt μ (fun b => flag (G b) * (1-p b)) ≤ 33*a)
    {E : B → Prop} (cmp : Compare μ p E a) :
    mass μ (fun b => G b ∧ ¬ E b) ≤ 36 * Real.sqrt a := by
  have h := Real.sqrt_pos.mpr ha
  refine (markov_failure μ hμ sub ha h cmp hp mean).trans ?_
  have eq := Real.sq_sqrt ha.le
  have le : a ≤ Real.sqrt a := by nlinarith
  have e : 33*a / Real.sqrt a = 33*Real.sqrt a := by
    rw [div_eq_iff h.ne']
    nlinarith
  linarith

section
variable {ν f : B → ℝ}

def weighted (ν f : B → ℝ) (b : B) := ν b * (f b)^2
omit [Fintype B] in
theorem weighted_nn (hν : ∀ b, 0 ≤ ν b) (f : B → ℝ) (b : B) :
    0 ≤ weighted ν f b := mul_nonneg (hν b) (sq_nonneg _)

theorem unweight (hν : ∀ b, 0 ≤ ν b) {G Q : B → Prop} {τ M : ℝ}
    (ht : 0 < τ) (hf : ∀ b, G b → τ ≤ f b)
    (hm : mass (weighted ν f) (fun b => G b ∧ Q b) ≤ M) :
    mass ν (fun b => G b ∧ Q b) ≤ M / τ^2 := by
  rw [le_div_iff₀ (sq_pos_of_pos ht),mass,sum_mul]
  refine le_trans (sum_le_sum ?_) hm
  intro b _
  by_cases g : G b ∧ Q b
  · simp only [flag_true g,mul_one]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le (hf b g.1) 2) (hν b)
  simp [g]

theorem weight_down (hν : ∀ b, 0 ≤ ν b) (hf : ∀ b, f b ∈ Set.Icc (0:ℝ) 1)
    (Q : B → Prop) : mass (weighted ν f) Q ≤ mass ν Q :=
  sum_le_sum fun b _ => mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (hν _) (pow_le_one₀ (hf b).1 (hf b).2)) (flag_nn _)

end

theorem numeric {a τ : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (ht : 0 < τ) (ht1 : τ ≤ 1) :
    let u := Real.sqrt (Real.sqrt a)
    ((18*a + 108*Real.sqrt a/τ^2)/(u/τ) + (u/τ+2*a))/τ^2 ≤ 132*u/τ^3 := by
  let u := Real.sqrt (Real.sqrt a)
  have hu : 0 < u := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr ha)
  have u2 : Real.sqrt a = u^2 := (Real.sq_sqrt (Real.sqrt_nonneg _)).symm
  have u4 : a = u^4 := by rw [show u^4 = (u^2)^2 by ring,← u2, Real.sq_sqrt ha.le]
  have u1 : u ≤ 1 := by
    have h := Real.sqrt_le_one.mpr ha1
    exact Real.sqrt_le_one.mpr h
  have e1 := mul_le_one₀ (pow_le_one₀ hu.le u1 (n := 2)) (sq_nonneg τ)
    (pow_le_one₀ ht.le ht1)
  have e2 := mul_le_one₀ (pow_le_one₀ hu.le u1 (n := 3)) ht.le ht1
  change ((18*a + 108*Real.sqrt a/τ^2)/(u/τ) + (u/τ+2*a))/τ^2 ≤ 132*u/τ^3
  rw [u2,u4]
  field_simp
  nlinarith only [e1,e2]

theorem parent_displacement {ν f : B → ℝ} (hν : ∀ b, 0 ≤ ν b)
    (subf : ∑ b, weighted ν f b ≤ 1)
    {a τ : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (ht : 0 < τ) (ht1 : τ ≤ 1)
    (G : B → Prop) (hf : ∀ b, G b → τ ≤ f b)
    {p : B → ℝ} (hp : ∀ b, p b ≤ 1)
    (mean : wgt (weighted ν f) (fun b => flag (G b) * (1-p b)) ≤
      18*a + 108*Real.sqrt a/τ^2)
    {E : B → Prop} (cmp : Compare (weighted ν f) p E a) :
    mass ν (fun b => G b ∧ ¬ E b) ≤ 132 * Real.sqrt (Real.sqrt a) / τ^3 :=
  (unweight hν ht hf (markov_failure _ (weighted_nn hν f) subf ha
    (div_pos (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr ha)) ht) cmp hp mean)).trans
    (numeric ha ha1 ht ht1)

#print axioms empirical_to_mean
#print axioms horizontal_displacement
#print axioms parent_displacement
end ConcreteF.Fluct
