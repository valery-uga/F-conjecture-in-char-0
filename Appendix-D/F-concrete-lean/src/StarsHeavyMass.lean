import StarsHeavyBasic

/-!
# Bounds on the mass of abundant rows with low third-color frequency
-/
open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.TriEnergy
noncomputable section
namespace ConcreteF.Row

variable {H k B J Y : Type*} [Fintype H] [Fintype B] [Fintype Y]

def Low (W : J → Witness H k) (a Θ : ℝ) (p : Pr H) : Prop :=
  Named W (2*a) p ∧ (∑ i, p i 3) ≤ Θ

def Broader (W : J → Witness H k) (a Θ : ℝ) (p : Pr H) : Prop :=
  Named W a p ∧ (∑ i, p i 3) ≤ 2*Θ

theorem low_thick (W : J → Witness H k) {a Θ : ℝ} (h : a ≤ Θ) :
    thick a (Low W a Θ) (Broader W a Θ) := by
  intro u v hu hd
  constructor
  · intro j
    have e := (abs_lt.mp ((distance_coord u v (W j).r (W j).c).trans_lt hd)).2
    linarith only [hu.1 j,e]
  · have e := (abs_lt.mp ((distance_sum u v 3).trans_lt hd)).1
    linarith only [hu.2,h,e]

omit [Fintype B] [Fintype H] in
theorem crowded_lower (X : H → k → B → Fin 4) (S : Y → Spot H k)
    {M : ℕ} {b : B} (h : Crowded X S M b) :
    (M:ℝ) ≤ probeCount X S 1 b + probeCount X S 2 b + probeCount X S 3 b := by
  let P := fun y => X (S y).r (S y).t b ≠ 0
  have hc : (M:ℝ) ≤ ((Finset.univ.filter P).card : ℝ) := Nat.cast_le.mpr h.le
  refine hc.trans ?_
  rw [← Finset.sum_boole]
  simp only [probeCount, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  generalize X (S y).r (S y).t b = c
  fin_cases c <;> simp (config := {decide := true}) [flag]

omit [Fintype H] in
theorem low_integral (μ : B → ℝ) (hw : ∀ b, 0 ≤ μ b)
    (X : H → k → B → Fin 4) (S : Y → Spot H k) (M : ℕ)
    (T : B → Prop) :
    (M:ℝ) * mass μ (fun b => T b ∧ Crowded X S M b) ≤
      wgt μ (fun b => flag (T b) * probeCount X S 1 b) +
      wgt μ (fun b => flag (T b) * probeCount X S 2 b) +
      wgt μ (fun b => flag (T b) * probeCount X S 3 b) := by
  change (M:ℝ) * wgt μ (fun b => flag (T b ∧ Crowded X S M b)) ≤ _
  rw [← mul_wgt, ← wgt_add, ← wgt_add]
  refine wgt_mono hw fun b => ?_
  rw [← mul_add, ← mul_add]
  by_cases g : T b ∧ Crowded X S M b
  · rw [flag_true g, flag_true g.1, one_mul, mul_one]
    exact crowded_lower X S g.2
  rw [flag_false g, mul_zero]
  exact mul_nonneg (flag_nn _) (add_nonneg (add_nonneg
    (Finset.sum_nonneg fun _ _ => flag_nn _) (Finset.sum_nonneg fun _ _ => flag_nn _))
    (Finset.sum_nonneg fun _ _ => flag_nn _))

theorem low_mass_algebra {α a Θ e m n Y : ℝ} (ha : 0 < a) (ua : a ≤ 1)
    (lt : 1 ≤ Θ) (large : 100000*Θ ≤ m*α*a^2) (sm : 100*n*e ≤ 1) (pm : 0 ≤ m)
    (count : m*Y ≤ (2*(2/a^2)+2*n*e)+(2*(2/a^2)+2*n*e)+(2*(2*Θ)+2*n*e)) :
    Y ≤ α/20 := by
  have po : 0 < m := lt_of_le_of_ne pm (by
    intro h
    rw [← h,zero_mul,zero_mul] at large
    linarith only [large,lt])
  have aa : 0 < a^2 := sq_pos_of_pos ha
  have sq : a^2 ≤ 1 := by nlinarith only [ha,ua]
  have up : m*Y ≤ 8/a^2 + 5*Θ := by
    rw [show (8:ℝ)/a^2 = 4*(2/a^2) by ring]
    linarith only [count,sm,lt]
  have bound : m*Y*a^2 ≤ 13*Θ := by
    have h := mul_le_mul_of_nonneg_right up aa.le
    rw [add_mul,div_mul_cancel₀ _ aa.ne'] at h
    have hΘ : 0 ≤ 5*Θ := by linarith only [lt]
    linarith only [h,lt,mul_le_of_le_one_right hΘ sq]
  apply le_of_mul_le_mul_left _ po
  apply le_of_mul_le_mul_right _ aa
  linarith only [bound,large,lt]

theorem low_mass
    (μ : B → ℝ) (hw : ∀ b, 0 ≤ μ b) (sub : ∑ b, μ b ≤ 1)
    (X : H → k → B → Fin 4) (p : H → Fin 4 → B → ℝ)
    (hp : ∀ i c b, p i c b ∈ Set.Icc (0:ℝ) 1)
    (W : J → Witness H k) (S : Y → Spot H k) (U : Finset k)
    {α a Θ e : ℝ} {M : ℕ}
    (pa : 0 < a) (ua : a ≤ 1) (lt : 1 ≤ Θ)
    (large : 100000*Θ ≤ (M:ℝ)*α*a^2) (he : 0 ≤ e)
    (small : 100*(Fintype.card H:ℝ)*e ≤ 1)
    (fib : ∀ i, (Finset.univ.filter fun y => (S y).r = i).card ≤ 2)
    (su : ∀ y, (S y).t ∈ U) (cmp : Comparison μ X p U a e)
    (one : Counts μ p W a 1) (two : Counts μ p W a 2) :
    mass μ (fun b => Low W a Θ (freq p b) ∧ Crowded X S M b) ≤ α/20 := by
  let T := fun b => Broader W a Θ (freq p b)
  have hh : ∀ b, T b → Named W a (freq p b) := fun _ h => h.1
  have three : wgt μ (fun b => flag (T b) * ∑ i, p i 3 b) ≤ 2*Θ := by
    refine wgt_cap μ hw sub (by linarith only [lt]) (fun b => ?_)
    by_cases h : T b
    · rw [flag_true h,one_mul]
      exact h.2
    rw [flag_false h,zero_mul]
    linarith only [lt]
  have th := low_thick W (ua.trans lt)
  have a1 := probe_bound μ hw X p hp S he fib su cmp th 1 (one T hh)
  have a2 := probe_bound μ hw X p hp S he fib su cmp th 2 (two T hh)
  have a3 := probe_bound μ hw X p hp S he fib su cmp th 3 three
  exact low_mass_algebra pa ua lt large small (Nat.cast_nonneg _) ((low_integral
    μ hw X S M (fun b => Low W a Θ (freq p b))).trans (add_le_add (add_le_add a1 a2) a3))

#print axioms low_mass
end ConcreteF.Row
