import FRMomSample

/-!
# Lower bound for the number of transported rich rays

In Note D, Section 6, take two independent samples of M directions
with replacement. The deterministic two-color intersection bound on
their union gives a sparse contribution at most 16/M after normalization.
We use M = 256/q in the dyadic application.
-/

open scoped Classical BigOperators
open ConcreteF.Final
noncomputable section
namespace ConcreteF.RayCount

variable {I V : Type*} [Fintype I] [Fintype V]

/-- The deterministic intersection bound used in the third-ray argument. -/
def RayHits (w : I → ℝ) (C D : I → V → Prop) : Prop :=
  ∀ A : Finset V, mass w (fun i => (∃ u ∈ A, C i u) ∧ ∃ v ∈ A, D i v) ≤
                       2 * (A.card : ℝ)

def pair (W : V → V → I → Prop) (u v : V) (i : I) : Prop := u ≠ v ∧ W u v i

/-- All counts divided by |V|³, with diagonal pairs omitted. -/
def third (w : I → ℝ) (W : V → V → I → Prop) (R : I → V → Prop) :=
  𝔼 u, 𝔼 v, 𝔼 l, mass w (fun i => pair W u v i ∧ R i l)

omit [Fintype V] in
theorem two_lists (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (C D : I → V → Prop) (h : RayHits w C D)
    {M : ℕ} (x y : Fin M → V) :
    mass w (fun i => Final.hit (C i) x ∧ Final.hit (D i) y) ≤ 4 * (M : ℝ) := by
  let A := Finset.univ.image x ∪ Finset.univ.image y
  have card : A.card ≤ M+M := by
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
    · simpa using (Finset.card_image_le (s := Finset.univ) (f := x))
    · simpa using (Finset.card_image_le (s := Finset.univ) (f := y))
  have card' : (A.card : ℝ) ≤ (M:ℝ)+(M:ℝ) := by exact_mod_cast card
  have inc : mass w (fun i => Final.hit (C i) x ∧ Final.hit (D i) y) ≤
      mass w (fun i => (∃ u ∈ A, C i u) ∧ ∃ v ∈ A, D i v) := by
    apply mass_mono hw
    rintro i ⟨⟨j,hj⟩,⟨k,hk⟩⟩
    exact ⟨⟨x j,Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)),hj⟩,
       ⟨y k,Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)),hk⟩⟩
  exact inc.trans ((h A).trans (by linarith))

variable [Nonempty V]

theorem sparse (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (C D : I → V → Prop) (h : RayHits w C D)
    {M : ℕ} (mp : 0 < M) :
    wgt w (fun i => flag (prob (C i) ≤ 1/(M:ℝ) ∧ prob (D i) ≤ 1/(M:ℝ)) *
                         prob (C i) * prob (D i)) ≤ 16 / (M:ℝ) := by
  have m := mom_two_samples w hw C D (fun _ (_ : Unit) => True)
    mp le_rfl (c := 4*(M:ℝ)) (fun x y _ => by
      simp only [and_true]
      exact two_lists w hw C D h x y)
  have pp : prob (fun _ : Unit => True) = 1 := by simp [prob,flag]
  simp only [pp,mul_one] at m
  convert m using 1
  field_simp
  ring

theorem prob_off_diag (u : V) (hN : 2 ≤ Fintype.card V) :
    (1:ℝ)/2 ≤ prob (fun v : V => u ≠ v) := by
  have bad : prob (fun v : V => u = v) = 1 / Fintype.card V := by
    rw [prob_card]
    have eq : (Finset.univ.filter fun v : V => u = v) = {u} := by
      ext v
      simp [eq_comm]
    rw [eq,Finset.card_singleton,Nat.cast_one]
  have htwo : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hN
  have low := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) htwo
  change (1:ℝ)/2 ≤ prob (fun v => ¬ u = v)
  rw [prob_not,bad]
  linarith

theorem pairs_lower (w : I → ℝ) (W : V → V → I → Prop)
    (hN : 2 ≤ Fintype.card V) {q : ℝ} (hq : 0 ≤ q)
    (h : ∀ u v, u ≠ v → q/2 ≤ mass w (W u v)) :
    q/4 ≤ 𝔼 u, 𝔼 v, mass w (pair W u v) := by
  refine Finset.le_expect Finset.univ_nonempty fun u _ => ?_
  calc
    q/4 ≤ (q/2) * prob (fun v : V => u ≠ v) := by
      rw [show q/4 = q/2 * (1/2) by ring]
      exact mul_le_mul_of_nonneg_left (prob_off_diag _ hN) (by positivity)
    _ ≤ _ := by
      rw [prob,Finset.mul_expect]
      apply expect_mono
      intro v
      by_cases ne : u ≠ v
      · have ep : pair W u v = W u v := by funext i; simp [pair,ne]
        rw [ep,flag_true ne,mul_one]
        exact h u v ne
      · simp [flag,ne,pair,mass]

def freq (W : V → V → I → Prop) (i : I) : ℝ :=
  𝔼 u, 𝔼 v, flag (pair W u v i)

omit [Nonempty V] in
theorem third_eq (w : I → ℝ) (W : V → V → I → Prop) (R : I → V → Prop) :
    third w W R = wgt w (fun i => freq W i * prob (R i)) := by
  simp only [third,mass,wgt,flag_and, Finset.expect_sum_comm,
    ← Finset.mul_expect, ← Finset.expect_mul, freq, prob]

theorem lower (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (C D : I → V → Prop) (h : RayHits w C D)
    (W : V → V → I → Prop)
    (cover : ∀ u v i, u ≠ v → W u v i → C i u ∧ D i v)
    (hN : 2 ≤ Fintype.card V) {q : ℝ} (hq : 0 ≤ q)
    (hW : ∀ u v, u ≠ v → q/2 ≤ mass w (W u v))
    {M : ℕ} (mp : 0 < M) (mb : 128 ≤ (M:ℝ)*q) :
    q/(8*(M:ℝ)) ≤ third w W C + third w W D := by
  have mpos : (0:ℝ)<M := by exact_mod_cast mp
  have lo : q/4 ≤ wgt w (freq W) := by
    simpa only [freq,wgt,mass,Finset.expect_sum_comm,← Finset.mul_expect] using
      pairs_lower w W hN hq hW
  have step : wgt w (freq W) ≤
      wgt w (fun i => flag (prob (C i) ≤ 1/(M:ℝ) ∧ prob (D i) ≤ 1/(M:ℝ)) *
                         prob (C i) * prob (D i)) +
       (M:ℝ) * (third w W C + third w W D) := by
    rw [third_eq,third_eq,← wgt_add,← mul_wgt,← wgt_add]
    apply wgt_mono hw
    intro i
    have nn : 0 ≤ freq W i := Finset.expect_nonneg (fun _ _ =>
      Finset.expect_nonneg (fun _ _ => flag_nn _))
    have pc := prob_nn (C i)
    have pd := prob_nn (D i)
    by_cases low : prob (C i) ≤ 1/(M:ℝ) ∧ prob (D i) ≤ 1/(M:ℝ)
    · rw [flag_true low,one_mul]
      refine le_add_of_le_of_nonneg ?_ (by positivity)
      unfold freq
      calc
        _ ≤ (𝔼 u : V, 𝔼 v : V, flag (C i u ∧ D i v)) := by
          apply expect_mono
          intro u
          apply expect_mono
          intro v
          exact flag_mono (fun a => cover u v i a.1 a.2)
        _ = _ := by simp only [flag_and,← Finset.mul_expect,← Finset.expect_mul,prob]
    · rw [flag_false low,zero_mul,zero_mul,zero_add]
      have frac : 1/(M:ℝ) ≤ prob (C i) + prob (D i) := by
        by_contra! bad
        exact low ⟨by linarith, by linarith⟩
      have big := (div_le_iff₀ mpos).mp frac
      nlinarith [mul_le_mul_of_nonneg_left big nn]
  have s := sparse w hw C D h mp
  have small : 16/(M:ℝ) ≤ q/8 := (div_le_iff₀ mpos).mpr (by linarith)
  apply (div_le_iff₀ (by positivity : (0:ℝ)<8*(M:ℝ))).mpr
  linarith

#print axioms lower
end ConcreteF.RayCount
