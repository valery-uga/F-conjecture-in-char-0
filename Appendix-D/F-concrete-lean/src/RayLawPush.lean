import RayLawAverage
import RayLawDefs

/-! # Grouping a finite sample law by its values -/
open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.TriEnergy
open ExplicitCurve (P E)
noncomputable section
namespace ConcreteF.RayLaw

variable {I X Y : Type*}

theorem subtype_avg (A : Finset X) (f : X → ℝ) :
    (𝔼 a : ↥A, f a.val) = 𝔼 a ∈ A, f a := by
  rw [Fintype.expect_eq_sum_div_card,Finset.expect_eq_sum_div_card,Fintype.card_coe,
    ← Finset.sum_attach A f,Finset.attach_eq_univ]

theorem compress [Fintype I] [Nonempty I] (v : I → X) :
    ∃ (S : Finset X) (q : ↥S → ℝ), IsLaw q ∧
      (∀ s : ↥S, ∃ i, v i = s.val) ∧
      (∀ s, q s = prob (fun i => v i = s.val)) ∧
      ∀ f : X → ℝ, wgt q (fun s => f s.val) = 𝔼 i, f (v i) := by
  let S := Finset.univ.image v
  let q := fun s : ↥S => prob (fun i => v i = s.val)
  have eq (f : X → ℝ) : wgt q (fun s => f s.val) = 𝔼 i, f (v i) := by
    simp only [wgt,q,prob,Finset.expect_mul]
    rw [← Finset.expect_sum_comm]
    apply Finset.expect_congr rfl
    intro i _
    let t : ↥S := ⟨v i,Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
    rw [Finset.sum_eq_single_of_mem t (Finset.mem_univ t)]
    · rw [flag_true (show v i = t.val from rfl),one_mul]
    intro s _ ne
    rw [flag_false (show v i ≠ s.val from fun e => ne (Subtype.ext e.symm)),zero_mul]
  refine ⟨S,q,⟨fun _ => prob_nn _,?_⟩,?_,fun _ => rfl,eq⟩
  · simpa only [wgt,mul_one,Fintype.expect_const] using eq (fun _ => 1)
  intro s
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp s.property
  exact ⟨i,hi⟩

theorem atom_bound [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (v : X × Y → I) (inj : ∀ x, Function.Injective (fun y => v (x,y))) (t : I) :
    prob (fun i => v i = t) ≤ (Fintype.card Y : ℝ)⁻¹ := by
  let T := Finset.univ.filter (fun i => v i = t)
  have unique : Function.Injective (fun i : ↥T => i.val.1) := by
    rintro ⟨⟨x,y⟩,h⟩ ⟨⟨x',y'⟩,h'⟩ eq
    change x = x' at eq
    subst x'
    have same : y = y' := inj x ((Finset.mem_filter.mp h).2.trans (Finset.mem_filter.mp h').2.symm)
    subst y'
    rfl
  have card : T.card ≤ Fintype.card X := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective _ unique
  rw [prob_card,Fintype.card_prod,Nat.cast_mul]
  apply (div_le_div_of_nonneg_right (show (T.card:ℝ) ≤ Fintype.card X by exact_mod_cast card)
    (by positivity : 0 ≤ (Fintype.card X:ℝ)*Fintype.card Y)).trans_eq
  field_simp

variable {k : Type*} [Field k] [CharZero k] {u : ℕ}

/-- The encoding can be the scalar itself, or the associated unit.
The finite law is indexed by distinct outputs of the chosen encoding. -/
theorem encoded (w : k) (hu : 100 ≤ u) (encode : ∀ b : k, b ≠ 0 → X)
    (read : X → k) (decode : ∀ b hb, read (encode b hb) = b) :
    ∃ (S : Finset X) (q : ↥S → ℝ), IsLaw q ∧
      (∀ s : ↥S, read s.val ≠ 0 ∧ RatFunc.C (read s.val) ∈ opSet w (E (E u))) ∧
      (∀ s, q s ≤ (u:ℝ)⁻¹) ∧
      ∀ r d : k, r ≠ 0 → RatFunc.C r ∈ opSet w u → RatFunc.C d ∈ opSet w u →
        ∀ f : k → ℝ, (∀ x, |f x| ≤ 1) →
        |wgt q (fun s => f (r*read s.val+d)) - wgt q (fun s => f (read s.val))| ≤ (u:ℝ)⁻¹ := by
  obtain ⟨A,B,hA,hB,count,nz,dep,err⟩ := affine_draw w hu
  have na : Nonempty ↥A := hA.to_subtype
  have nb : Nonempty ↥B := hB.to_subtype
  let draw := fun i : ↥A × ↥B => (i.1.val:k)*i.2.val
  have nonzero (i : ↥A × ↥B) : draw i ≠ 0 := mul_ne_zero i.1.val.ne_zero (nz _ i.2.property)
  let v := fun i => encode (draw i) (nonzero i)
  have eq (i : ↥A × ↥B) : read (v i) = (i.1.val:k)*i.2.val := decode _ _
  obtain ⟨S,q,law,image,atom,av⟩ := compress v
  have inner (f : k → ℝ) : wgt q (fun s => f (read s.val)) =
      𝔼 a ∈ A, 𝔼 b ∈ B, f ((a:k)*b) := by
    rw [av (fun x => f (read x)),expect_prod]
    simp only [eq]
    rw [← subtype_avg A (fun a => 𝔼 b ∈ B, f ((a:k)*b))]
    exact Finset.expect_congr rfl fun i _ => subtype_avg B (fun b => f ((i.val:k)*b))
  refine ⟨S,q,law,?_,?_,?_⟩
  · intro s
    obtain ⟨i,hi⟩ := image s
    rw [← hi,eq]
    exact ⟨nonzero i,dep _ i.1.property _ i.2.property⟩
  · have inj (a : ↥A) : Function.Injective (fun b => v (a,b)) := by
      intro b c e
      have same := congrArg read e
      rw [eq,eq] at same
      exact Subtype.ext (mul_left_cancel₀ a.val.ne_zero same)
    intro s
    rw [atom]
    refine (atom_bound v inj _).trans ?_
    rw [Fintype.card_coe,← one_div,← one_div]
    exact one_div_le_one_div_of_le
      (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast count)
  intro r d hr dr dd f hf
  rw [inner (fun x => f (r*x+d)),inner f]
  exact err r d hr dr dd f hf

#print axioms compress
#print axioms encoded
end ConcreteF.RayLaw
