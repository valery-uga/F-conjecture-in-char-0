import FRBase

/-!
# Calculus of normalized finite sums

All expectations use the uniform probability on a finite type. The outer
weights on colorings need not sum to one. Restricted injections are used
only between spaces with equal cardinality and have no normalizing factor.
-/

open scoped Classical BigOperators
noncomputable section
namespace ConcreteF.Final

variable {A B I : Type*} [Fintype A] [Fintype B] [Fintype I]

theorem expect_prod (f : A × B → ℝ) :
    (𝔼 z, f z) = 𝔼 x, 𝔼 y, f (x,y) := by
  simp only [Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type, Fintype.card_prod,
    Nat.cast_mul, ← Finset.sum_div]
  rw [div_div, mul_comm]

theorem expect_prod' (f : A → B → ℝ) :
    (𝔼 z : A × B, f z.1 z.2) = 𝔼 x, 𝔼 y, f x y :=
  expect_prod (fun z => f z.1 z.2)

theorem expect_swap (f : A → B → ℝ) :
    (𝔼 x, 𝔼 y, f x y) = 𝔼 y, 𝔼 x, f x y := Finset.expect_comm _ _ _

theorem expect_mono {f g : A → ℝ} (le : ∀ a, f a ≤ g a) :
    (𝔼 a, f a) ≤ 𝔼 a, g a := Finset.expect_le_expect fun a _ => le a

theorem expect_eq_of_injective (f : A → A) (hf : Function.Injective f) (g : A → ℝ) :
    (𝔼 a, g (f a)) = 𝔼 a, g a := by
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,rfl⟩)
  exact Fintype.expect_equiv e _ _ (fun _ => rfl)

theorem expect_le_of_injOn (hc : Fintype.card A = Fintype.card B)
    (P : A → Prop) (f : A → B) (inj : Set.InjOn f {a | P a})
    (g : B → ℝ) (nn : ∀ b, 0 ≤ g b) :
    (𝔼 a, flag (P a) * g (f a)) ≤ 𝔼 b, g b := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, hc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  let s := Finset.univ.filter P
  have hi : Set.InjOn f (s : Set A) :=
    inj.mono fun a ha => (Finset.mem_filter.mp ha).2
  calc
    _ = ∑ a ∈ s, g (f a) := by
      unfold s
      rw [Finset.sum_filter]
      simp only [flag, ite_mul, one_mul, zero_mul]
    _ = ∑ b ∈ s.image f, g b := (Finset.sum_image hi).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun b _ _ => nn b)

theorem expect_of_bijective (f : A → B) (hf : Function.Bijective f) (g : B → ℝ) :
    (𝔼 a, g (f a)) = 𝔼 b, g b :=
  Fintype.expect_equiv (Equiv.ofBijective f hf) _ _ (fun _ => rfl)

theorem prob_nn (P : A → Prop) : 0 ≤ prob P :=
  Finset.expect_nonneg (fun _ _ => flag_nn _)

theorem prob_le_one [Nonempty A] (P : A → Prop) : prob P ≤ 1 :=
  Finset.expect_le Finset.univ_nonempty (fun _ _ => flag_le _)

theorem prob_mono {P Q : A → Prop} (h : ∀ x, P x → Q x) : prob P ≤ prob Q :=
  expect_mono (fun x => flag_mono (h x))

theorem prob_congr {P Q : A → Prop} (h : ∀ x, P x ↔ Q x) : prob P = prob Q :=
  congrArg prob (funext fun x => propext (h x))

theorem prob_prod (P : A × B → Prop) :
    prob P = 𝔼 a, prob (fun b => P (a,b)) :=
  expect_prod (fun z => flag (P z))

theorem prob_product (P : A → Prop) (Q : B → Prop) :
    prob (fun z : A × B => P z.1 ∧ Q z.2) = prob P * prob Q := by
  rw [prob_prod]
  simp only [prob,flag_and,Fintype.expect_mul_expect]

theorem flag_or_le (P Q : Prop) : flag (P ∨ Q) ≤ flag P + flag Q := by
  by_cases h : P
  · rw [flag_true (.inl h), flag_true h]
    exact le_add_of_nonneg_right (flag_nn _)
  simp [flag,h]

theorem prob_union_le (P Q : A → Prop) :
    prob (fun a => P a ∨ Q a) ≤ prob P + prob Q := by
  unfold prob
  rw [← Finset.expect_add_distrib]
  exact expect_mono fun _ => flag_or_le _ _

theorem flag_not (P : Prop) : flag (¬P) = 1 - flag P := by
  by_cases h : P <;> simp [h]

theorem prob_not [Nonempty A] (P : A → Prop) :
    prob (fun x => ¬P x) = 1 - prob P := by
  simp only [prob, flag_not, Finset.expect_sub_distrib, Fintype.expect_const]

theorem prob_le_of_injOn (hc : Fintype.card A = Fintype.card B)
    (P : A → Prop) (f : A → B) (inj : Set.InjOn f {a | P a})
    (Q : B → Prop) (map : ∀ a, P a → Q (f a)) :
    prob P ≤ prob Q := by
  refine le_trans ?_ (expect_le_of_injOn hc P f inj (fun b => flag (Q b)) (fun b => flag_nn _))
  apply expect_mono
  intro a
  by_cases h : P a <;> simp [h]
  rw [flag_true (map a h)]

theorem prob_card (P : A → Prop) :
    prob P = ((Finset.univ.filter P).card : ℝ) / Fintype.card A := by
  simp only [prob, Fintype.expect_eq_sum_div_card, flag, Finset.sum_boole]

theorem wgt_mono {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) {f g : I → ℝ}
    (le : ∀ i, f i ≤ g i) : wgt w f ≤ wgt w g :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le i) (hw i)

theorem wgt_nn {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) {f : I → ℝ}
    (hf : ∀ i, 0 ≤ f i) : 0 ≤ wgt w f :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hf i)

theorem mass_mono {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) {P Q : I → Prop}
    (h : ∀ i, P i → Q i) : mass w P ≤ mass w Q :=
  wgt_mono hw (f := fun i => flag (P i)) (g := fun i => flag (Q i))
    (fun i => flag_mono (h i))

theorem mass_nn {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (P : I → Prop) : 0 ≤ mass w P :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (flag_nn _)

theorem wgt_add (w f g : I → ℝ) :
    wgt w (fun i => f i + g i) = wgt w f + wgt w g := by
  simp only [wgt, mul_add, Finset.sum_add_distrib]

theorem wgt_mul (w f : I → ℝ) (a : ℝ) :
    wgt w (fun i => f i * a) = wgt w f * a := by
  simp only [wgt, Finset.sum_mul, mul_assoc]

theorem mul_wgt (w f : I → ℝ) (a : ℝ) :
    wgt w (fun i => a * f i) = a * wgt w f := by
  simp only [wgt, Finset.mul_sum, mul_left_comm (w _) a]

theorem wgt_expect (w : I → ℝ) (f : I → A → ℝ) :
    wgt w (fun i => 𝔼 a, f i a) = 𝔼 a, wgt w (fun i => f i a) := by
  simp only [wgt, Finset.mul_expect]
  simp only [Fintype.expect_eq_sum_div_card, ← Finset.sum_div]
  rw [Finset.sum_comm]

theorem mass_expect (w : I → ℝ) (P : I → A → Prop) :
    wgt w (fun i => prob (P i)) = 𝔼 a, mass w (fun i => P i a) :=
  wgt_expect w (fun i a => flag (P i a))

theorem mass_union_le {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (P Q : I → Prop) :
    mass w (fun i => P i ∨ Q i) ≤ mass w P + mass w Q := by
  rw [show mass w P = wgt w (fun i => flag (P i)) from rfl,
    show mass w Q = wgt w (fun i => flag (Q i)) from rfl, ← wgt_add]
  exact wgt_mono hw (f := fun i => flag (P i ∨ Q i)) (fun i => flag_or_le _ _)

#print axioms expect_prod
#print axioms expect_le_of_injOn
#print axioms wgt_expect
end ConcreteF.Final
