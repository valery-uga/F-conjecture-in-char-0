import RayCountLower

/-!
# The last counting contradiction for the two rays

In the D count, fix the first direction and the third, and vary the second.
In the C count the transported pair is reversed, so the second direction
and the third are fixed and the first varies. A fresh exceptional mass δ
is allowed for every ordered triple. There is no exceptional event taken
uniformly over all directions.
-/

open scoped Classical BigOperators
open ConcreteF.Final
noncomputable section
namespace ConcreteF.RayCount

variable {I J V : Type*} [Fintype I] [Fintype J] [Fintype V]

/-- Eligibility after transport, in the order of the fixed direction u,
the varying direction v, and the third direction l. -/
structure ThirdBound (w : I → ℝ) (Wuv : V → V → I → Prop) (R : I → V → Prop)
    (μ : J → ℝ) (W : J → Prop) (δ κ : ℝ) : Prop where
  estimate : ∃ eligible : V → V → V → J → Prop,
    (∀ u v l, u ≠ v →
      mass w (fun i => Wuv u v i ∧ R i l) ≤
        mass μ (fun j => W j ∧ eligible u v l j) + δ) ∧
    (∀ u l j, W j →
      ((Finset.univ.filter fun v => u ≠ v ∧ eligible u v l j).card : ℝ)
           ≤ κ * Fintype.card V)

theorem from_transport {w : I → ℝ} {Wuv : V → V → I → Prop} {R : I → V → Prop}
    {μ : J → ℝ} (hμ : ∀ j, 0 ≤ μ j) {W : J → Prop} {δ κ : ℝ}
    (pull eligible : V → V → V → J → Prop)
    (transport : ∀ u v l, u ≠ v →
      mass w (fun i => Wuv u v i ∧ R i l) =
        mass μ (fun j => W j ∧ pull u v l j))
    (exception : ∀ u v l, u ≠ v →
      mass μ (fun j => W j ∧ pull u v l j ∧ ¬ eligible u v l j) ≤ δ)
    (count : ∀ u l j, W j →
      ((Finset.univ.filter fun v => u ≠ v ∧ eligible u v l j).card : ℝ)
           ≤ κ * Fintype.card V) :
    ThirdBound w Wuv R μ W δ κ := by
  refine ⟨eligible,?_,count⟩
  intro u v l ne
  rw [transport u v l ne]
  refine le_trans ?_ ((mass_union_le hμ (fun j => W j ∧ eligible u v l j)
    (fun j => W j ∧ pull u v l j ∧ ¬ eligible u v l j)).trans
        (add_le_add le_rfl (exception u v l ne)))
  apply mass_mono hμ
  rintro j ⟨wj,pj⟩
  by_cases a : eligible u v l j
  · exact Or.inl ⟨wj,a⟩
  · exact Or.inr ⟨wj,pj,a⟩

variable [Nonempty V]

theorem upper {w : I → ℝ} {Wuv : V → V → I → Prop} {R : I → V → Prop}
    {μ : J → ℝ} (hμ : ∀ j, 0 ≤ μ j) {W : J → Prop} {δ κ : ℝ}
    (d : 0 ≤ δ) (bound : ThirdBound w Wuv R μ W δ κ) :
    third w Wuv R ≤ κ * mass μ W + δ := by
  obtain ⟨eligible,step,count⟩ := bound.estimate
  unfold third
  apply Finset.expect_le Finset.univ_nonempty
  intro u _
  rw [expect_swap]
  apply Finset.expect_le Finset.univ_nonempty
  intro l _
  let P := fun (j : J) v => u ≠ v ∧ eligible u v l j
  have hm : wgt μ (fun j => prob (fun v => W j ∧ P j v)) ≤ κ * mass μ W := by
    change _ ≤ κ * wgt μ (fun j => flag (W j))
    rw [← mul_wgt]
    apply wgt_mono hμ
    intro j
    by_cases ok : W j
    · simp only [ok,true_and,flag_true,mul_one]
      rw [prob_card]
      apply (div_le_iff₀ (by positivity : (0:ℝ) < Fintype.card V)).mpr
      refine le_trans ?_ (count u l j ok)
      apply le_of_eq
      apply congrArg (fun n : ℕ => (n : ℝ))
      apply congrArg Finset.card
      ext v
      simp [P]
    · simp [ok,prob,flag]
  have massAvg := mass_expect μ (fun j v => W j ∧ P j v)
  rw [massAvg] at hm
  calc
    _ ≤ 𝔼 v, (mass μ (fun j => W j ∧ P j v) + δ) := by
      apply expect_mono
      intro v
      by_cases ne : u ≠ v
      · simpa [pair,P,ne] using step u v l ne
      · simpa [pair,P,ne,mass,flag] using d
    _ ≤ _ := by rw [Finset.expect_add_distrib,Fintype.expect_const]; exact add_le_add hm le_rfl

omit [Nonempty V] in
theorem third_swap (w : I → ℝ) (W : V → V → I → Prop) (R : I → V → Prop) :
    third w (fun u v => W v u) R = third w W R := by
  unfold third
  rw [expect_swap]
  simp only [pair,ne_comm]

/-- Contradiction between the lower and upper bounds in Note D, Section 6.
All sample counts and weights are finite, and the table weights are
not required to be probability weights. -/
theorem contradiction {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    {μ : J → ℝ} (hμ : ∀ j, 0 ≤ μ j)
    {W : J → Prop} {C D : I → V → Prop} {Wuv : V → V → I → Prop}
    {q δ κ : ℝ} {M : ℕ} (hN : 2 ≤ Fintype.card V)
    (hq : 0 ≤ q) (d : 0 ≤ δ) (k : 0 ≤ κ)
    (mp : 0 < M) (mb : 128 ≤ (M:ℝ)*q)
    (gap : 2*δ+4*κ < q/(8*(M:ℝ)))
    (lo : q/2 ≤ mass μ W) (hi : mass μ W ≤ 2)
    (transport : ∀ u v, u ≠ v → mass w (Wuv u v) = mass μ W)
    (cover : ∀ u v i, u ≠ v → Wuv u v i → C i u ∧ D i v)
    (hits : RayHits w C D)
    (ct : ThirdBound w (fun u v => Wuv v u) C μ W δ κ)
    (dt : ThirdBound w Wuv D μ W δ κ) : False := by
  have wl : ∀ u v, u ≠ v → q/2 ≤ mass w (Wuv u v) :=
     fun u v n => lo.trans_eq (transport u v n).symm
  have h := lower w hw C D hits Wuv cover hN hq wl mp mb
  have c := upper hμ d ct
  rw [third_swap] at c
  have z := upper hμ d dt
  linarith [mul_le_mul_of_nonneg_left hi k]

/-- Numerical margins used above. For q = 4^(-s), use M = 256 * 4^s. -/
theorem margins {q : ℝ} (pos : 0 < q) (unit : q ≤ 1)
    {M : ℕ} (eq : (M:ℝ)*q = 256) :
    128 ≤ (M:ℝ)*q ∧
      2*(q/256)^10 + 4*(q^2/2^24) < q/(8*(M:ℝ)) := by
  have mm : 0 < (M : ℝ) := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg h pos.le
    linarith
  have p : q^10 ≤ q^2 := pow_le_pow_of_le_one pos.le unit (by decide)
  have e : q/(8*(M:ℝ)) = q^2/2048 := by
    rw [div_eq_div_iff (by positivity) (by norm_num)]
    linear_combination -8*q*eq
  rw [e,div_pow]
  constructor
  · linarith
  · linarith [sq_pos_of_pos pos]

#print axioms from_transport
#print axioms upper
#print axioms contradiction
#print axioms margins
end ConcreteF.RayCount
