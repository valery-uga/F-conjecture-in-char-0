import FRPoleVector
import VecBasic

/-!
# Pointwise clipping and finite-table mass estimates

We work directly on the group-position product, whose finite core has
weight T.wt. These estimates also apply to vectors supported on translates
of that core. All sums outside the core in this file are dominated by
finitely supported nonnegative functions.
-/
open scoped Classical
open ConcreteF.Final
noncomputable section
namespace ConcreteF.TriEnergy
variable {k : Type*} [Field k] (T : Table k)

section Numerical
variable {L τ u e δ a b : ℝ}

theorem clip_scalar_le (ha : 0 ≤ a) (hb : 0 ≤ b) (hL : 0 ≤ L) :
    (a - L*b)⁺ ≤ a := by
  rw [posPart_def]
  exact sup_le (sub_le_self _ (mul_nonneg hL hb)) ha

theorem clip_scalar_prod (ha : 0 ≤ a) (hb : 0 ≤ b) (hL : 0 < L) :
    L * (b * (a - L*b)⁺) ≤ a^2 := by
  rcases le_total (a-L*b) 0 with neg|pos
  · rw [posPart_def, sup_eq_right.mpr neg, mul_zero, mul_zero]
    exact sq_nonneg _
  rw [← mul_assoc,sq]
  exact mul_le_mul (sub_nonneg.mp pos) (clip_scalar_le ha hb hL.le)
    (posPart_nonneg _) ha

theorem clip_scalar_event (hL : 0 < L) (ha : τ ≤ a)
    (hb : b < τ/(2*L)) : τ/2 ≤ (a - L*b)⁺ := by
  apply le_trans _ (le_posPart _)
  linarith [(lt_div_iff₀ (by positivity : 0 < 2*L)).mp hb]

/-- The choice of L and e for the signed-places lemma, with error 2e. -/
theorem clip_budget (ht : 0 < τ) (hL : 1 ≤ L)
    (many : 64 ≤ L*δ*τ^2) (small : 128*(1+L)*e ≤ δ*τ^2) :
    2/τ^2 * (L⁻¹ + (1+L)*(2*e)) ≤ δ/16 := by
  have invs : L⁻¹ ≤ δ*τ^2/64 := by
    rw [inv_eq_one_div, div_le_iff₀ (by linarith : 0 < L)]
    linarith
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < τ^2)]
  linarith

/-- Budget for disjoint-place separation, including the translation exclusion. -/
theorem clip_separation_budget (ht : 0 < τ) (hL : 1 ≤ L) (hd : 0 < δ)
    (many : 16 ≤ L*δ*τ^2) (small : 64*(1+L)*u ≤ δ*τ^2) :
    2/τ^2 * (L⁻¹ + (1+L)*u) + δ/4 < δ := by
  have invs : L⁻¹ ≤ δ*τ^2/16 := by
    rw [inv_eq_one_div, div_le_iff₀ (by linarith : 0 < L)]
    linarith
  rw [← lt_sub_iff_add_lt,div_mul_eq_mul_div,div_lt_iff₀ (by positivity : 0 < τ^2)]
  linarith [show 0 < δ*τ^2 by positivity]

end Numerical

/-- Restrict the sum of products to the core before applying a pointwise
lower bound on a test event. -/
theorem core_level_pair {f g : T.Point → ℝ} (hf : FiniteVec T f)
    (nf : 0 ≤ f) (ng : 0 ≤ g) {a : ℝ} (E : T.Active → Prop)
    (h : ∀ i, E i → a ≤ f (row T T.core i) * g (row T T.core i)) :
    mass T.wt E * a ≤ pair T f g := by
  have summ := hf.pair_summable g
  have le := summ.sum_le_tsum (Finset.univ.image (row T T.core))
    (fun i _ => mul_nonneg (mul_nonneg (vol_nn T i) (nf i)) (ng i))
  rw [Finset.sum_image (row_injective T T.core).injOn] at le
  unfold pair
  apply le_trans _ le
  rw [mass,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (T.wt_nn i)
  by_cases he : E i
  · rw [flag_true he,one_mul]
    exact h i he
  · rw [flag_false he,zero_mul]
    exact mul_nonneg (nf _) (ng _)

/-- A one-sided Markov bound restricted to any event on the core. -/
theorem high_on_event (E : T.Active → Prop) (f : T.Point → ℝ)
    {β : ℝ} (hp : 0 < β) :
    mass T.wt (fun i => E i ∧ β ≤ f (row T T.core i)) * β^2 ≤ T.energyOn E f := by
  rw [mass, Finset.sum_mul,Table.energyOn]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hh : E i ∧ β ≤ f (row T T.core i)
  · rw [flag_true hh,flag_true hh.1,mul_one]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hh.2 2) (T.wt_nn _)
  · rw [flag_false hh,mul_zero,zero_mul]
    exact mul_nonneg (mul_nonneg (T.wt_nn _) (flag_nn _)) (sq_nonneg _)

theorem high_on_event_lt (E : T.Active → Prop) (f : T.Point → ℝ)
    {β a : ℝ} (hp : 0 < β) (h : T.energyOn E f < a * β^2) :
    mass T.wt (fun i => E i ∧ β ≤ f (row T T.core i)) < a :=
  (mul_lt_mul_iff_left₀ (sq_pos_of_pos hp)).mp ((high_on_event T E f hp).trans_lt h)

variable {f g b : T.Point → ℝ} {L τ : ℝ}

theorem clip_le (ng : 0 ≤ g) (nb : 0 ≤ b) (hL : 0 ≤ L) :
    (g - L • b)⁺ ≤ g := fun i => clip_scalar_le (ng i) (nb i) hL

theorem clip_pair_product (hb : FiniteVec T b) (hg : FiniteVec T g)
    (nb : 0 ≤ b) (ng : 0 ≤ g) (hL : 0 < L) :
    pair T b (g-L • b)⁺ ≤ L⁻¹ * sqNorm T g := by
  rw [inv_mul_eq_div,le_div_iff₀ hL,mul_comm,← pair_smul_left]
  unfold pair sqNorm
  refine Summable.tsum_le_tsum ?_ ((hb.smul L).pair_summable _) hg.sq_summable
  intro i
  rw [mul_assoc,Pi.smul_apply,smul_eq_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (clip_scalar_prod (ng i) (nb i) hL) (vol_nn T i)

/-- Coverage by both originals, but not by the average. -/
def clipEvent (f g b : T.Point → ℝ) (τ L : ℝ) (i : T.Active) : Prop :=
  τ ≤ f (row T T.core i) ∧ τ ≤ g (row T T.core i) ∧ b (row T T.core i) < τ/(2*L)

theorem clip_pair_mass (hf : FiniteVec T f) (nf : 0 ≤ f)
    (ht : 0 < τ) (hL : 0 < L) :
    mass T.wt (clipEvent T f g b τ L) ≤ 2/τ^2 * pair T f (g-L • b)⁺ := by
  have bound : mass T.wt (clipEvent T f g b τ L) * (τ^2 / 2) ≤ pair T f (g-L • b)⁺ := by
    refine core_level_pair T hf nf (posPart_nonneg _) _ ?_
    rintro i ⟨hi,hg,hb⟩
    rw [sq, mul_div_assoc]
    exact mul_le_mul hi (clip_scalar_event hL hg hb) (by positivity) (nf _)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < τ^2)]
  linarith only [bound]

theorem clip_pair_le (hb : FiniteVec T b) (hg : FiniteVec T g)
    (nb : 0 ≤ b) (ng : 0 ≤ g) (hL : 0 < L) (bg : rootNorm T g ≤ 1) :
    pair T b (g-L • b)⁺ ≤ L⁻¹ := by
  have r : sqNorm T g ≤ 1 := by
    rw [← rootNorm_sq]
    exact pow_le_one₀ (rootNorm_nn T g) bg
  exact (clip_pair_product T hb hg nb ng hL).trans
    (mul_le_of_le_one_right (by positivity) r)

theorem clipSqFinite (hf : FiniteVec T f) : T.squareFinite f := hf.sq_summable

#print axioms clip_pair_product
#print axioms clip_pair_mass
#print axioms core_level_pair
#print axioms high_on_event_lt
#print axioms clip_budget
end ConcreteF.TriEnergy
