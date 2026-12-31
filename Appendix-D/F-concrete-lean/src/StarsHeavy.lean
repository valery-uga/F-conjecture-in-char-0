import StarsHeavyMass

/-!
# The row-count alternative for the third color

The two controlled colors and the upper estimate for each crowded row
force a large third profile on at least four fifths of the initial mass.
A third bounded profile rules this out on regular events.
-/
open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.TriEnergy
noncomputable section
namespace ConcreteF.Row

variable {H k B J Y : Type*} [Fintype H] [Fintype B] [Fintype J] [Fintype Y]

def dropped (X : H → k → B → Fin 4) (p : H → Fin 4 → B → ℝ)
    (W : J → Witness H k) (a : ℝ) (j : J) (b : B) :=
  flag (p (W j).r (W j).c b < 2*a) * flag (X (W j).r (W j).t b = (W j).c)

theorem heavy_cover (μ : B → ℝ) (hw : ∀ b,0 ≤ μ b)
    (X : H → k → B → Fin 4) (p : H → Fin 4 → B → ℝ)
    (W : J → Witness H k) (S : Y → Spot H k) {a Θ : ℝ} (pa : 0 < a) (M : ℕ) :
    mass μ (fun b => Seen X W b ∧ Crowded X S M b) ≤
      (∑ j, wgt μ (dropped X p W a j)) +
      mass μ (fun b => Low W a Θ (freq p b) ∧ Crowded X S M b) +
      mass μ (fun b => High W a Θ (freq p b)) := by
  let L := fun b => Low W a Θ (freq p b) ∧ Crowded X S M b
  let G := fun b => High W a Θ (freq p b)
  change wgt μ (fun b => flag _) ≤ _ + wgt μ (fun b => flag (L b)) + wgt μ (fun b => flag (G b))
  rw [← wgt_sum, ← wgt_add, ← wgt_add]
  refine wgt_mono hw (fun b => ?_)
  have nn (j : J) : 0 ≤ dropped X p W a j b := mul_nonneg (flag_nn _) (flag_nn _)
  have ns : 0 ≤ ∑ j, dropped X p W a j b := Finset.sum_nonneg (fun j _ => nn j)
  by_cases ev : Seen X W b ∧ Crowded X S M b
  · rw [flag_true ev]
    by_cases named : Named W (2*a) (freq p b)
    · rcases le_or_gt (∑ i, freq p b i 3) Θ with lo|hi
      · have ht : L b := ⟨⟨named,lo⟩,ev.2⟩
        rw [flag_true ht]
        exact (le_add_of_nonneg_left ns).trans (le_add_of_nonneg_right (flag_nn _))
      · have ht : G b := ⟨fun j => (show a ≤ 2*a by linarith only [pa]).trans (named j),hi⟩
        rw [flag_true ht]
        exact le_add_of_nonneg_left (add_nonneg ns (flag_nn _))
    unfold Named at named
    obtain ⟨j,hj⟩ := not_forall.mp named
    have pick : dropped X p W a j b = 1 := by
      unfold dropped
      rw [flag_true (show p (W j).r (W j).c b < 2*a from lt_of_not_ge hj),
        flag_true (ev.1 j),one_mul]
    have charge := Finset.single_le_sum (f := fun j => dropped X p W a j b)
      (fun i _ => nn i) (Finset.mem_univ j)
    rw [pick] at charge
    exact ((charge.trans (le_add_of_nonneg_right (flag_nn _))).trans (le_add_of_nonneg_right (flag_nn _)))
  rw [flag_false ev]
  exact add_nonneg (add_nonneg ns (flag_nn _)) (flag_nn _)

theorem heavy (μ : B → ℝ) (hw : ∀ b,0 ≤ μ b) (sub : ∑ b,μ b ≤ 1)
    (X : H → k → B → Fin 4) (p : H → Fin 4 → B → ℝ)
    (hp : ∀ i c b, p i c b ∈ Set.Icc (0:ℝ) 1)
    (W : J → Witness H k) (S : Y → Spot H k) (U : Finset k)
    {α a Θ e : ℝ} {M : ℕ} (ha : α ∈ Set.Ioc (0:ℝ) 1) (sc : a = α/256) (lt : 1 ≤ Θ)
    (large : 100000*Θ ≤ (M:ℝ)*α*a^2) (he : 0 ≤ e) (tiny : e ≤ a)
    (small : 100*(Fintype.card H:ℝ)*e ≤ 1) (few : Fintype.card J ≤ 8)
    (fib : ∀ i, (Finset.univ.filter fun y => (S y).r = i).card ≤ 2)
    (wu : ∀ j, (W j).t ∈ U) (su : ∀ y, (S y).t ∈ U)
    (cmp : Comparison μ X p U a e)
    (abund : 99*α/100 ≤ mass μ (fun b => Seen X W b ∧ Crowded X S M b))
    (one : Counts μ p W a 1) (two : Counts μ p W a 2) :
    4*α/5 ≤ mass μ (fun b => High W a Θ (freq p b)) := by
  have pa : 0 < a := by linarith only [ha.1,sc]
  have ua : a ≤ 1 := by linarith only [ha.2,sc]
  have low := low_mass μ hw sub X p hp W S U pa ua lt large he small fib su cmp one two
  have miss : (∑ j, wgt μ (dropped X p W a j)) ≤ 8*(3*a+e) := by
    apply (Finset.sum_le_sum (s := Finset.univ)
      (fun j _ => threshold_loss μ hw sub X p pa cmp (W j) (wu j))).trans
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast few) (by positivity)
  have h := (abund.trans (heavy_cover (Θ := Θ) μ hw X p W S pa M)).trans
    (add_le_add (add_le_add miss low) le_rfl)
  linarith only [h,ha.1,tiny,sc]

omit [Fintype J] in
theorem heavy_false (μ : B → ℝ) (hw : ∀ b,0 ≤ μ b)
    (p : H → Fin 4 → B → ℝ) (W : J → Witness H k)
    {a Θ α : ℝ} (pos : 0 < a) (lt : 0 < Θ) (big : 2 < (4*α/5)*Θ*a^2)
    (high : 4*α/5 ≤ mass μ (fun b => High W a Θ (freq p b)))
    (three : Counts μ p W a 3) : False := by
  let G := fun b => High W a Θ (freq p b)
  have h : mass μ G * Θ ≤ wgt μ (fun b => flag (G b) * ∑ i, p i 3 b) := by
    rw [mass, Finset.sum_mul,wgt]
    refine Finset.sum_le_sum (fun b _ => ?_)
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (hw b)
    by_cases ev : G b
    · exact mul_le_mul_of_nonneg_left ev.2.le (flag_nn _)
    rw [flag_false ev,zero_mul,zero_mul]
  have up := ((mul_le_mul_of_nonneg_right high lt.le).trans h).trans (three G (fun b hb => hb.1))
  exact big.not_ge ((le_div_iff₀ (sq_pos_of_pos pos)).mp up)

#print axioms heavy
#print axioms heavy_false
end ConcreteF.Row
