import FluctuationVariance

/-!
# Weighted row fluctuations and error bounds

A test of the product law on three other scalar coordinates controls
the expectation against every bounded function of the base variable.
This also controls the weight-dependent variance in Note H.
-/
open scoped BigOperators Classical RealInnerProductSpace
open ConcreteF.Final ConcreteF.TriEnergy
open Finset Function
noncomputable section
namespace ConcreteF.Fluct

universe u v w
variable {B : Type u} {I : Type v} {S : I → Type w}
  [Fintype B] [Fintype I] [∀ i, Fintype (S i)]
variable (q : ScalarLaws B S) (μ : B → ℝ)
  (hq : ∀ b i, IsLaw (q b i)) (hμ : ∀ b, 0 ≤ μ b)
  (hsub : ∑ b, μ b ≤ 1)

def constObs (p : B → ℝ) : Obs B S := fun b _ => p b
def Times (p : B → ℝ) (x : Obs B S) : Obs B S := fun b s => p b * x b s
def diff (F : Obs B S) (p : B → ℝ) : Obs B S := fun b s => F b s - p b

theorem integral_add (f g : Obs B S) :
    integral q μ (fun b s => f b s + g b s) = integral q μ f + integral q μ g := by
  simp only [integral,wgt_add]

theorem integral_mul (a : ℝ) (f : Obs B S) :
    integral q μ (fun b s => a * f b s) = a * integral q μ f := by
  simp only [integral,mul_wgt]

theorem integral_sub (f g : Obs B S) :
    integral q μ (fun b s => f b s - g b s) = integral q μ f - integral q μ g := by
  simp only [integral,wgt,mul_sub,sum_sub_distrib]

theorem integral_sum {T : Type*} [Fintype T] (f : T → Obs B S) :
    integral q μ (fun b s => ∑ i, f i b s) = ∑ i, integral q μ (f i) := by
  simp only [integral,wgt_sum]

include hq in
theorem integral_const (p : B → ℝ) :
    integral q μ (fun b _ => p b) = wgt μ p := by
  unfold integral
  exact wgt_congr _ fun b => (law q hq b).const _

include hq hμ in
theorem integral_mono {f g : Obs B S} (h : ∀ b s, f b s ≤ g b s) :
    integral q μ f ≤ integral q μ g :=
  wgt_mono hμ fun b => wgt_mono (law q hq b).nn (h b)

include hq hμ hsub in
theorem integral_le {f : Obs B S} {a : ℝ} (ha : 0 ≤ a) (h : ∀ b s, f b s ≤ a) :
    integral q μ f ≤ a := by
  refine (integral_mono q μ hq hμ (g := fun _ _ => a) h).trans ?_
  rw [integral_const q μ hq,wgt,← sum_mul]
  exact mul_le_of_le_one_left ha hsub

include hq hμ hsub in
theorem n2_bound {x : Obs B S} {a : ℝ} (h : ∀ b s, |x b s| ≤ a) :
    n2 q μ x ≤ a^2 :=
  integral_le q μ hq hμ hsub (sq_nonneg _) fun b s => sq_le_sq.mpr
    ((h b s).trans (le_abs_self _))

include hq hμ in
theorem n2_times (p : B → ℝ) (hp : ∀ b, |p b| ≤ 1) (x : Obs B S) :
    n2 q μ (Times p x) ≤ n2 q μ x := by
  unfold n2
  apply integral_mono q μ hq hμ
  intro b s
  apply sq_le_sq.mpr
  rw [Times,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hp b)

omit [Fintype B] [Fintype I] in
theorem avg_times (i : I) (p : B → ℝ) (x : Obs B S) :
    avg q i (Times p x) = Times p (avg q i x) := by
  funext b s
  exact mul_wgt _ _ _

include hq hμ in
theorem integral_avg (i : I) (f : Obs B S) :
    integral q μ (avg q i f) = integral q μ f := by
  let e : Obs B S := constObs (fun _ => 1)
  have h (g : Obs B S) : ⟪embed q μ e, embed q μ g⟫ = integral q μ g := by
    rw [embed_inner q μ hq hμ]
    simp only [e,constObs,one_mul]
  rw [← h,← coord_embed q μ hq,← coord_adj,coord_fixed q μ hq
    (show Ignores i e from fun _ _ _ => rfl),h]

include hq hμ in
theorem integral_avg3 (j k l : I) (f : Obs B S) :
    integral q μ (avg3 q j k l f) = integral q μ f := by
  simp only [avg3,integral_avg q μ hq hμ]

include hq hμ hsub in
theorem test_mean {ε : ℝ} (hε : 0 ≤ ε) {x : Obs B S} {j k l : I}
    (hj : n2 q μ (avg3 q j k l x) ≤ ε^2)
    (p : B → ℝ) (hp : ∀ b, |p b| ≤ 1) :
    |integral q μ (Times p x)| ≤ ε := by
  have he : integral q μ (Times p x) =
      ⟪embed q μ (constObs p), embed q μ (avg3 q j k l x)⟫ := by
    rw [← integral_avg3 q μ hq hμ j k l,embed_inner q μ hq hμ]
    simp only [avg3,avg_times,constObs]
    rfl
  have hn : ‖embed q μ (constObs p)‖ ≤ 1 := by
    have t := n2_bound q μ hq hμ hsub (x := constObs p) (fun b _ => hp b)
    rw [← embed_norm q μ hq hμ] at t
    nlinarith
  have hn' : ‖embed q μ (avg3 q j k l x)‖ ≤ ε := by
    rw [← embed_norm q μ hq hμ] at hj
    nlinarith
  rw [he,← Real.norm_eq_abs]
  exact (norm_inner_le_norm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hn).trans hn')

include hq hμ in
theorem test_times {ε : ℝ} {x : I → Obs B S} (ht : Test q μ ε x)
    (p : I → B → ℝ) (hp : ∀ i b, |p i b| ≤ 1) :
    Test q μ ε (fun i => Times (p i) (x i)) := by
  intro i j k l h
  simp only [avg3,avg_times]
  exact (n2_times q μ hq hμ (p i) (hp i) _).trans (ht i j k l h)

include hq hμ hsub in
theorem weighted_square {ε : ℝ} (hε : 0 ≤ ε)
    (f : Obs B S) (p r : B → ℝ) (hf : ∀ b s, f b s ∈ Set.Icc 0 1)
    (hp : ∀ b, p b ∈ Set.Icc 0 1) (hr : ∀ b, |r b| ≤ 1)
    {j k l : I} (ht : n2 q μ (avg3 q j k l (diff f p)) ≤ ε^2) :
    n2 q μ (Times r (diff f p)) ≤ wgt μ (fun b => (r b)^2 * p b) + ε := by
  let a (b : B) := (r b)^2 * (1-2*p b)
  have ha (b : B) : |a b| ≤ 1 := by
    unfold a
    rw [abs_mul,abs_pow]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) (hr b))).trans
      (abs_le.mpr (by constructor <;> linarith [(hp b).1,(hp b).2]))
  have est := (le_abs_self _).trans (test_mean q μ hq hμ hsub hε ht a ha)
  refine le_trans ?_ (add_le_add le_rfl est)
  rw [← integral_const q μ hq,← integral_add]
  refine integral_mono q μ hq hμ ?_
  intro b s
  dsimp only [Times,diff,a]
  have sqf := mul_le_of_le_one_right (hf b s).1 (hf b s).2
  nlinarith only [mul_nonneg (sq_nonneg (r b)) (add_nonneg
    (sub_nonneg.mpr sqf) (sq_nonneg (p b)))]

include hq hμ hsub in
theorem weighted_variance {ε : ℝ} (hε : 0 ≤ ε) (hm : 4 ≤ Fintype.card I)
    (F : I → Obs B S) (Q r : I → B → ℝ) (hf : ∀ i b s, F i b s ∈ Set.Icc 0 1)
    (hp : ∀ i b, Q i b ∈ Set.Icc 0 1) (hr : ∀ i b, |r i b| ≤ 1)
    (hi : ∀ i, Ignores i (F i)) (ht : Test q μ ε (fun i => diff (F i) (Q i))) :
    n2 q μ (∑ i, Times (r i) (diff (F i) (Q i))) ≤
      3 * (∑ i, wgt μ (fun b => (r i b)^2 * Q i b)) +
        3 * Fintype.card I * ε + (Fintype.card I : ℝ)^5 * ε^2 := by
  have hs (i : I) : Ignores i (Times (r i) (diff (F i) (Q i))) := by
    intro b s a
    simp only [Times,diff,hi i b s a]
  have per (i : I) : n2 q μ (Times (r i) (diff (F i) (Q i))) ≤
      wgt μ (fun b => (r i b)^2 * Q i b) + ε := by
    obtain ⟨j,k,l,h⟩ := apart_exists hm i
    exact weighted_square q μ hq hμ hsub hε _ _ _ (hf i) (hp i) (hr i) (ht i j k l h)
  have h := Finset.sum_le_sum (s := univ) (fun i _ => per i)
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at h
  refine (variance q μ hq hμ _ hs (test_times q μ hq hμ ht r hr)).trans ?_
  linarith only [h]

#print axioms weighted_variance
#print axioms test_mean
end ConcreteF.Fluct
