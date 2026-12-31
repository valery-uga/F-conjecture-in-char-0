import RayLawScalar

/-!
# Affine stability of a product of two independent scalar samples

Average first over the multiplicative variable with the translation
fixed. The remaining translation acts on the inner additive variable
by the original displacement divided by the multiplier.
-/
open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.Motions
open ExplicitCurve (P E)
noncomputable section
namespace ConcreteF.RayLaw

variable {k : Type*} [Field k] {u : ℕ}

theorem additive_move {B : Finset k} (hB : B.Nonempty) (hu : 0 < u) (d : k)
    (edge : 4*u*(B.filter fun b => d+b ∉ B).card ≤ B.card)
    (f : k → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    |(𝔼 b ∈ B, f (d+b)) - (𝔼 b ∈ B, f b)| ≤ (2*(u:ℝ))⁻¹ := by
  let v := @Multiplicative.ofAdd k
  let F := B.image v
  have vi : Function.Injective v := Multiplicative.ofAdd.injective
  have mem (x : k) : v x ∈ F ↔ x ∈ B := by
    constructor
    · intro h
      obtain ⟨y,hy,e⟩ := Finset.mem_image.mp h
      exact vi e ▸ hy
    exact Finset.mem_image_of_mem _
  have card : F.card = B.card := Finset.card_image_of_injective _ vi
  have e : 4*u*excess F (v d) ≤ F.card := by
    have eq : excess F (v d) = (B.filter fun b => d+b ∉ B).card := by
      symm
      apply Finset.card_bij (fun b _ => v b)
      · intro b h
        obtain ⟨hb,he⟩ := Finset.mem_filter.mp h
        exact Finset.mem_filter.mpr ⟨(mem b).mpr hb,mt (mem (d+b)).mp he⟩
      · exact fun _ _ _ _ e => vi e
      intro y hy
      obtain ⟨hy,he⟩ := Finset.mem_filter.mp hy
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
      exact ⟨b,Finset.mem_filter.mpr ⟨hb,mt (mem (d+b)).mpr he⟩,rfl⟩
    rw [eq,card]
    exact edge
  have test (g : Multiplicative k → ℝ) : (𝔼 x ∈ F, g x) = 𝔼 y ∈ B, g (v y) := by
    rw [Finset.expect_eq_sum_div_card,Finset.expect_eq_sum_div_card,card]
    unfold F
    rw [Finset.sum_image vi.injOn]
  have z := move (F := F) (hB.image _) hu _ e (fun t => f t.toAdd) (fun _ => hf _)
  rw [test,test] at z
  exact z

theorem additive [CharZero k] (w : k) (hu : 100 ≤ u) :
    ∃ B : Finset k, B.Nonempty ∧ 4*u ≤ B.card ∧
      (∀ b ∈ B, b ≠ 0 ∧ RatFunc.C b ∈ opSet w (P (height u)+1)) ∧
      ∀ d : k, RatFunc.C d ∈ opSet w u → ∀ f : k → ℝ, (∀ x, |f x| ≤ 1) →
        |(𝔼 b ∈ B, f (d+b)) - (𝔼 b ∈ B, f b)| ≤ (2*(u:ℝ))⁻¹ := by
  obtain ⟨B,hB,card,dep,b⟩ := translations w hu
  exact ⟨B,hB,card,dep,fun d hd => additive_move hB (by omega) _ (b d hd)⟩

theorem avg_bound {X : Type*} {A : Finset X} (hA : A.Nonempty)
    {f : X → ℝ} {b : ℝ} (h : ∀ x ∈ A, |f x| ≤ b) : |𝔼 x ∈ A, f x| ≤ b := by
  rw [Finset.expect_eq_sum_div_card,abs_div,abs_of_nonneg (Nat.cast_nonneg A.card : 0 ≤ (A.card:ℝ)),
    div_le_iff₀ (Nat.cast_pos.mpr (Finset.card_pos.mpr hA))]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h).trans_eq ?_)
  rw [Finset.sum_const,nsmul_eq_mul,mul_comm]

theorem affine_draw [CharZero k] (w : k) (hu : 100 ≤ u) :
    ∃ (A : Finset kˣ) (B : Finset k), A.Nonempty ∧ B.Nonempty ∧ u ≤ B.card ∧
      (∀ b ∈ B, b ≠ 0) ∧
      (∀ a ∈ A, ∀ b ∈ B, RatFunc.C ((a:k)*b) ∈ opSet w (E (E u))) ∧
      ∀ r d : k, r ≠ 0 → RatFunc.C r ∈ opSet w u → RatFunc.C d ∈ opSet w u →
        ∀ f : k → ℝ, (∀ x, |f x| ≤ 1) →
        |(𝔼 a ∈ A, 𝔼 b ∈ B, f (r*((a:k)*b)+d)) -
          (𝔼 a ∈ A, 𝔼 b ∈ B, f ((a:k)*b))| ≤ (u:ℝ)⁻¹ := by
  have hu' := hu.trans (E.grows _)
  obtain ⟨A,hA,da,mul⟩ := multiplicative w hu
  obtain ⟨B,hB,card,db,add⟩ := additive w hu'
  have room₁ := room hu
  have room₂ := room hu'
  have k₁ := P.grows (height u)
  have k₂ := (le_height (E u)).trans (P.grows _)
  have k₃ := (le_height u).trans k₁
  refine ⟨A,B,hA,hB,by omega,fun b hb => (db _ hb).1,?_,?_⟩
  · intro a ha b hb
    rw [map_mul]
    exact opSet_mono _ (show P (height (E u))+1+1 ≤ E (E u) by omega)
      (opSet_mul (opSet_mono _ (by omega) (da _ ha)) (db _ hb).2)
  intro r d hr dr dd f hf
  let g := fun a : kˣ => 𝔼 b ∈ B, f ((a:k)*b+d)
  have first := mul (Units.mk0 r hr) dr g (fun _ => avg_bound hB (fun _ _ => hf _))
  simp only [g,Units.val_mul,Units.val_mk0,mul_assoc] at first
  have second :
      |(𝔼 a ∈ A, 𝔼 b ∈ B, f ((a:k)*b+d)) - (𝔼 a ∈ A, 𝔼 b ∈ B, f ((a:k)*b))| ≤
        (2*(E u:ℝ))⁻¹ := by
    rw [← Finset.expect_sub_distrib]
    apply avg_bound hA
    intro a ha
    have dep : RatFunc.C (d/(a:k)) ∈ opSet w (E u) := by
      rw [map_div₀]
      exact opSet_mono _ (show height u+1 ≤ E u by omega)
        (opSet_div (opSet_mono _ (le_height _) dd) (da _ ha))
    have step := add _ dep (fun b => f ((a:k)*b)) (fun _ => hf _)
    simpa only [mul_add,mul_div_cancel₀ _ a.ne_zero,add_comm d] using step
  refine (abs_sub_le _ _ _).trans ((add_le_add first second).trans ?_)
  have pos : 0 < (u:ℝ) := by exact_mod_cast (show 0 < u by omega)
  have le : (u:ℝ) ≤ E u := by exact_mod_cast E.grows u
  have inv : (2*(E u:ℝ))⁻¹ ≤ (2*(u:ℝ))⁻¹ :=
    by
      rw [← one_div,← one_div]
      exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  exact (add_le_add le_rfl inv).trans_eq (by field_simp; norm_num)

#print axioms additive
#print axioms affine_draw
end ConcreteF.RayLaw
