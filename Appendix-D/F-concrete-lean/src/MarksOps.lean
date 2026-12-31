import Marks

/-!
# Rational expressions of bounded arithmetic depth

Start with 0, 1, t and the chosen constant w. At each step one may use
two values from the preceding step in any field operation. Division is
totalized in Lean, so division by zero contributes only the existing mark 0.
-/

open scoped Classical
noncomputable section
namespace ConcreteF

variable {K : Type*} [Field K]

/-- All values of expressions of depth at most d. -/
def opSet (w : K) : ℕ → Finset (RatFunc K)
  | 0 => {0,1,RatFunc.X,RatFunc.C w}
  | d+1 =>
    let s := opSet w d
    s ∪ s.image₂ (·+·) s ∪ s.image₂ (·-·) s ∪ s.image₂ (·*·) s ∪ s.image₂ (·/·) s

variable {w : K} {x y : RatFunc K} {d e : ℕ}

theorem mem_opSet_succ :
    x ∈ opSet w (d+1) ↔ x ∈ opSet w d ∨
      (∃ u ∈ opSet w d, ∃ v ∈ opSet w d, u + v = x) ∨
      (∃ u ∈ opSet w d, ∃ v ∈ opSet w d, u - v = x) ∨
      (∃ u ∈ opSet w d, ∃ v ∈ opSet w d, u * v = x) ∨
      (∃ u ∈ opSet w d, ∃ v ∈ opSet w d, u / v = x) := by
  simp only [opSet,Finset.mem_union,Finset.mem_image₂,or_assoc]

theorem opSet_mono (w : K) (h : d ≤ e) : opSet w d ⊆ opSet w e := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact fun _ ht => mem_opSet_succ.mpr (.inl (ih ht))

theorem opSet_zero (w : K) (d : ℕ) : 0 ∈ opSet w d :=
  opSet_mono w (Nat.zero_le d) (by simp [opSet])

theorem opSet_one (w : K) (d : ℕ) : 1 ∈ opSet w d :=
  opSet_mono w (Nat.zero_le d) (by simp [opSet])

theorem opSet_X (w : K) (d : ℕ) : RatFunc.X ∈ opSet w d :=
  opSet_mono w (Nat.zero_le d) (by simp [opSet])

theorem opSet_C (w : K) (d : ℕ) : RatFunc.C w ∈ opSet w d :=
  opSet_mono w (Nat.zero_le d) (by simp [opSet])

theorem opSet_initial (w : K) (d : ℕ) : {0,1,RatFunc.X} ⊆ opSet w d :=
  Finset.insert_subset (opSet_zero w d) (Finset.insert_subset
    (opSet_one w d) (Finset.singleton_subset_iff.mpr (opSet_X w d)))

theorem opSet_add (hx : x ∈ opSet w d) (hy : y ∈ opSet w d) :
    x + y ∈ opSet w (d+1) :=
  mem_opSet_succ.mpr (.inr (.inl ⟨x,hx,y,hy,rfl⟩))

theorem opSet_sub (hx : x ∈ opSet w d) (hy : y ∈ opSet w d) :
    x - y ∈ opSet w (d+1) :=
  mem_opSet_succ.mpr (.inr (.inr (.inl ⟨x,hx,y,hy,rfl⟩)))

theorem opSet_mul (hx : x ∈ opSet w d) (hy : y ∈ opSet w d) :
    x * y ∈ opSet w (d+1) :=
  mem_opSet_succ.mpr (.inr (.inr (.inr (.inl ⟨x,hx,y,hy,rfl⟩))))

theorem opSet_div (hx : x ∈ opSet w d) (hy : y ∈ opSet w d) :
    x / y ∈ opSet w (d+1) :=
  mem_opSet_succ.mpr (.inr (.inr (.inr (.inr ⟨x,hx,y,hy,rfl⟩))))

theorem opSet_neg (hx : x ∈ opSet w d) : -x ∈ opSet w (d+1) := by
  simpa only [zero_sub] using opSet_sub (opSet_zero w d) hx

theorem opSet_inv (hx : x ∈ opSet w d) : x⁻¹ ∈ opSet w (d+1) := by
  simpa only [one_div] using opSet_div (opSet_one w d) hx

theorem opSet_card_step (w : K) (d : ℕ) :
    (opSet w (d+1)).card ≤ (opSet w d).card + 4*(opSet w d).card^2 := by
  let s := opSet w d
  have h (f : RatFunc K → RatFunc K → RatFunc K) :
      (s.image₂ f s).card ≤ s.card^2 := by
    rw [sq]
    exact Finset.card_image₂_le f s s
  have step (s₁ : Finset (RatFunc K)) (f : RatFunc K → RatFunc K → RatFunc K) :
      (s₁ ∪ s.image₂ f s).card ≤ s₁.card + s.card^2 :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_left (h f) _)
  rw [opSet]
  change (((s ∪ s.image₂ (·+·) s ∪ s.image₂ (·-·) s ∪ s.image₂ (·*·) s ∪ s.image₂ (·/·) s)).card ≤
    s.card + 4*s.card^2)
  simp only [show s.card + 4*s.card^2 = s.card + s.card^2 + s.card^2 + s.card^2 + s.card^2 by omega]
  exact (step _ _).trans (Nat.add_le_add_right ((step _ _).trans
    (Nat.add_le_add_right ((step _ _).trans (Nat.add_le_add_right (step _ _) _)) _)) _)

theorem opSet_card (w : K) (d : ℕ) :
    (opSet w d).card ≤ 2^(2^(2+2*d)) := by
  induction d with
  | zero =>
    rw [opSet]
    have h (x : RatFunc K) (s : Finset (RatFunc K)) : (insert x s).card ≤ s.card + 1 :=
      Finset.card_insert_le _ _
    have a := h 0 {1,RatFunc.X,RatFunc.C w}
    have b := h 1 {RatFunc.X,RatFunc.C w}
    have c := h RatFunc.X {RatFunc.C w}
    rw [Finset.card_singleton] at c
    norm_num
    omega
  | succ d ih =>
    have e : 2^(2^(2+2*(d+1))) = (2^(2^(2+2*d)))^4 := by
      rw [show 2+2*(d+1) = 2+2*d+2 by omega, pow_add 2 (2+2*d), pow_mul]
      rfl
    rw [e]
    apply (opSet_card_step w d).trans
    set A : ℕ := 2^(2^(2+2*d))
    have ha : 16 ≤ A := by
      exact Nat.pow_le_pow_right (by decide : 0 < 2)
        (Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ 2+2*d by omega))
    have h₂ : A ≤ A^2 := Nat.le_self_pow (by decide) _
    have h₃ : 5 ≤ A^2 := by omega
    calc
      _ ≤ A^2 + 4*A^2 := Nat.add_le_add (ih.trans h₂)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ih _))
      _ = 5*A^2 := by omega
      _ ≤ A^2 * A^2 := Nat.mul_le_mul_right _ h₃
      _ = A^4 := by ring

#print axioms opSet_mono
#print axioms opSet_add
#print axioms opSet_div
#print axioms opSet_card

end ConcreteF
