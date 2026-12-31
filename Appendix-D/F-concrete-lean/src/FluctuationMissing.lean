import FluctuationWeighted

/-!
# Converting variance bounds into tests for missing patterns

All mass is on finite spaces. The event G depends only on the base point.
The assumption of a missing pattern is only needed on the positive-mass
part of G. The row weights in the first estimate may depend on the
base point.
-/
open scoped BigOperators Classical
open ConcreteF.Final ConcreteF.TriEnergy
open Finset Function
noncomputable section
namespace ConcreteF.Fluct

variable {B I : Type*} {S : I → Type*}
  [Fintype B] [Fintype I] [∀ i, Fintype (S i)]
variable (q : ScalarLaws B S) (μ : B → ℝ)
  (hq : ∀ b i, IsLaw (q b i)) (hμ : ∀ b, 0 ≤ μ b) (hsub : ∑ b, μ b ≤ 1)

include hq hμ in
theorem integral_mono_pos {f g : Obs B S} (h : ∀ b, 0 < μ b → ∀ s, f b s ≤ g b s) :
    integral q μ f ≤ integral q μ g := by
  refine Finset.sum_le_sum fun b _ => ?_
  rcases (hμ b).eq_or_lt with e|p
  · rw [← e,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (wgt_mono (law q hq b).nn (h b p)) p.le

include hq hμ hsub in
theorem missing_estimate {ε : ℝ} (he : 0 ≤ ε) (hm : 4 ≤ Fintype.card I)
    (F : I → Obs B S) (Q r : I → B → ℝ)
    (hf : ∀ i b s, F i b s ∈ Set.Icc 0 1) (hp : ∀ i b, Q i b ∈ Set.Icc 0 1)
    (hr : ∀ i b, |r i b| ≤ 1)
    (hi : ∀ i, Ignores i (F i)) (ht : Test q μ ε (fun i => diff (F i) (Q i)))
    (G : B → Prop) {L U : ℝ} (hL : 0 < L) (hU : 0 ≤ U)
    (lo : ∀ b, G b → L ≤ ∑ i, r i b * Q i b)
    (up : ∀ b, ∑ i, (r i b)^2 * Q i b ≤ U) :
    integral q μ (fun b s => flag (G b ∧ ∀ i, F i b s = 0)) ≤
      (3*U + 3*Fintype.card I*ε + (Fintype.card I:ℝ)^5 * ε^2)/L^2 := by
  have bnd : (∑ i, wgt μ (fun b => (r i b)^2 * Q i b)) ≤ U := by
    rw [← wgt_sum μ (fun i b => (r i b)^2 * Q i b)]
    refine (wgt_mono hμ up).trans ?_
    rw [wgt,← Finset.sum_mul]
    exact mul_le_of_le_one_left hU hsub
  have v := weighted_variance q μ hq hμ hsub he hm F Q r hf hp hr hi ht
  rw [le_div_iff₀ (sq_pos_of_pos hL),mul_comm,← integral_mul]
  refine le_trans ?_ (v.trans (by linarith only [bnd]))
  unfold n2
  apply integral_mono q μ hq hμ
  intro b s
  by_cases h : G b ∧ ∀ i, F i b s = 0
  · rw [flag_true h,mul_one]
    simp only [Finset.sum_apply,Times,diff,h.2,zero_sub,mul_neg,sum_neg_distrib,neg_sq]
    exact pow_le_pow_left₀ hL.le (lo b h.1) 2
  · rw [flag_false h,mul_zero]
    exact sq_nonneg _

/-- The common constraints on each of the four pattern tables. -/
structure Ready (ε : ℝ) (F : Fin 4 → I → Obs B S) (Q : Fin 4 → I → B → ℝ) : Prop where
  f_unit : ∀ p i b s, F p i b s ∈ Set.Icc 0 1
  q_unit : ∀ p i b, Q p i b ∈ Set.Icc 0 1
  ignores : ∀ p i, Ignores i (F p i)
  test : ∀ p, Test q μ ε (fun i => diff (F p i) (Q p i))

variable {ε : ℝ} {F : Fin 4 → I → Obs B S} {Q : Fin 4 → I → B → ℝ}
  (he : 0 ≤ ε) (hm : 4 ≤ Fintype.card I) (h : Ready q μ ε F Q)

def Absent (μ : B → ℝ) (G : B → Prop) (F : Fin 4 → I → Obs B S) :=
  ∀ b, 0 < μ b → G b → ∀ s, ∃ p, ∀ i, F p i b s = 0

include hq hμ hsub he hm h in
theorem rows_estimate (G : B → Prop) (i₀ : I) (miss : Absent μ G F)
    (r : I → B → ℝ) (hr : ∀ i b, |r i b| ≤ 1)
    {L U a : ℝ} (hL : 0 < L) (hU : 0 ≤ U)
    (lo : ∀ p, p ≠ 3 → ∀ b, G b → L ≤ ∑ i, r i b * Q p i b)
    (up : ∀ p, p ≠ 3 → ∀ b, ∑ i, (r i b)^2 * Q p i b ≤ U)
    (lb : ∀ b, G b → a^3 ≤ Q 3 i₀ b) :
    a^3 * mass μ G ≤ ε +
      3 * ((3*U + 3*Fintype.card I*ε + (Fintype.card I:ℝ)^5 * ε^2)/L^2) := by
  let E := (3*U + 3*Fintype.card I*ε + (Fintype.card I:ℝ)^5 * ε^2)/L^2
  let M (p : Fin 4) : Obs B S := fun b s => flag (G b ∧ ∀ i, F p i b s = 0)
  have hm' (p : Fin 4) (hp : p ≠ 3) : integral q μ (M p) ≤ E :=
    missing_estimate q μ hq hμ hsub he hm _ _ r (h.f_unit p) (h.q_unit p) hr
      (h.ignores p) (h.test p) G hL hU (lo p hp) (up p hp)
  let f := Times (fun b => flag (G b)) (F 3 i₀)
  have bnd : integral q μ f ≤ 3 * E := by
    have a0 := hm' 0 (by decide)
    have a1 := hm' 1 (by decide)
    have a2 := hm' 2 (by decide)
    have add : integral q μ (fun b s => (M 0 b s + M 1 b s) + M 2 b s) ≤ 3*E := by
      rw [integral_add,integral_add]
      linarith only [a0,a1,a2]
    refine le_trans (integral_mono_pos q μ hq hμ ?_) add
    intro b hb s
    have nn (p : Fin 4) : 0 ≤ M p b s := flag_nn _
    by_cases hg : G b
    · change flag (G b)* F 3 i₀ b s ≤ _
      rw [flag_true hg,one_mul]
      obtain ⟨p,hp⟩ := miss b hb hg s
      have one : M p b s = 1 := flag_true ⟨hg,hp⟩
      have f1 := (h.f_unit 3 i₀ b s).2
      have cp : p=0 ∨ p=1 ∨ p=2 ∨ p=3 := by omega
      rcases cp with rfl|rfl|rfl|rfl
      · linarith only [one,f1,nn 1,nn 2]
      · linarith only [one,f1,nn 0,nn 2]
      · linarith only [one,f1,nn 0,nn 1]
      · rw [hp]
        exact add_nonneg (add_nonneg (nn _) (nn _)) (nn _)
    · change flag (G b)* F 3 i₀ b s ≤ _
      rw [flag_false hg,zero_mul]
      exact add_nonneg (add_nonneg (nn _) (nn _)) (nn _)
  obtain ⟨j,k,l,hA⟩ := apart_exists hm i₀
  have test := (abs_le.mp (test_mean q μ hq hμ hsub he (h.test 3 i₀ j k l hA)
    (fun b => flag (G b)) (fun _ => by rw [abs_of_nonneg (flag_nn _)]; exact flag_le _))).1
  have e : integral q μ (Times (fun b => flag (G b)) (diff (F 3 i₀) (Q 3 i₀))) =
      integral q μ f - wgt μ (fun b => flag (G b)*Q 3 i₀ b) := by
    unfold Times diff
    simp only [mul_sub,integral_sub,integral_const q μ hq]
    rfl
  have lb' : a^3 * mass μ G ≤ wgt μ (fun b => flag (G b)*Q 3 i₀ b) := by
    change a^3 * wgt μ (fun b => flag (G b)) ≤ _
    rw [← mul_wgt]
    apply wgt_mono hμ
    intro b
    by_cases hg : G b
    · simpa only [hg, flag_true,one_mul,mul_one] using lb b hg
    · simp [hg]
  rw [e] at test
  change a^3 * mass μ G ≤ ε + 3*E
  linarith only [lb',test,bnd]

include hq hμ hsub he hm h in
theorem six_estimate (G : B → Prop) (miss : Absent μ G F)
    {a : ℝ} (ha : 0 < a) (lb : ∀ p i b, G b → a^3 ≤ Q p i b) :
    mass μ G ≤ 4 * ((3*(Fintype.card I:ℝ) + 3*Fintype.card I*ε +
      (Fintype.card I:ℝ)^5 * ε^2) / ((Fintype.card I:ℝ)*a^3)^2) := by
  let M (p : Fin 4) : Obs B S := fun b s => flag (G b ∧ ∀ i, F p i b s = 0)
  have pos : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr (by omega)
  have upper (p : Fin 4) (b : B) :
      ∑ i, ((1:ℝ)^2 * Q p i b) ≤ (Fintype.card I:ℝ) := by
    simpa only [one_pow,one_mul,sum_const,card_univ,nsmul_eq_mul,mul_one] using
      (sum_le_sum (s := univ) (fun i _ => (h.q_unit p i b).2))
  have lower (p : Fin 4) (b : B) (hb : G b) :
      (Fintype.card I:ℝ)*a^3 ≤ ∑ i, (1:ℝ)*Q p i b := by
    simpa only [one_mul,sum_const,card_univ,nsmul_eq_mul] using
      (sum_le_sum (s := univ) (fun i _ => lb p i b hb))
  have h1 (p : Fin 4) := missing_estimate q μ hq hμ hsub he hm (F p) (Q p)
    (fun _ _ => 1) (h.f_unit p) (h.q_unit p) (fun _ _ => le_of_eq abs_one)
    (h.ignores p) (h.test p) G (mul_pos pos (pow_pos ha 3)) pos.le (lower p) (upper p)
  have h2 : mass μ G ≤ ∑ p, integral q μ (M p) := by
    rw [← integral_sum]
    change wgt μ (fun b => flag (G b)) ≤ _
    rw [← integral_const q μ hq]
    apply integral_mono_pos q μ hq hμ
    intro b hb s
    by_cases hg : G b
    · obtain ⟨p,hp⟩ := miss b hb hg s
      have e : M p b s = 1 := flag_true ⟨hg,hp⟩
      rw [flag_true hg,← e]
      exact single_le_sum (f := fun t => M t b s) (fun _ _ => flag_nn _) (mem_univ _)
    rw [flag_false hg]
    exact sum_nonneg fun _ _ => flag_nn _
  refine h2.trans ?_
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] using
    sum_le_sum (s := univ) (fun p _ => h1 p)

#print axioms rows_estimate
#print axioms six_estimate
end ConcreteF.Fluct
