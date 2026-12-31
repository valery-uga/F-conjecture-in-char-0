import WordInduction

/-!
# A numerical density Hales–Jewett bound for arbitrary finite alphabets

Let x dominate 100, the size of the alphabet and the reciprocal of
the desired density. Length H₁[id](x) suffices. This bound comes from
the explicit finite argument in the Word modules. We use the elementary
alphabet equivalence from the DensityHalesJewett development in FullProof
(Jan Hubička et al., Apache 2.0).
-/
open scoped Classical
open DensityHalesJewett Combinatorics
open ExplicitCurve
noncomputable section
namespace ConcreteF.WordEst
set_option maxHeartbeats 900000
set_option maxRecDepth 3000
variable {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    {A : Size} {x n : ℕ} {δ : ℝ}

theorem change_alphabet (e : α ≃ β) (h : Bound α A) : Bound β A := by
  intro x hx hb
  have ha := (Fintype.card_congr e).le.trans hb
  rw [←extremal_alphabet_equiv e]
  exact h x hx ha

theorem combine (A : Size) (i j : ℕ) : bank (bank A i) j = bank A (i+j) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [bank_step,ih]; rfl

theorem induction_fin (k : ℕ) : Bound (Fin (k+1)) (bank identity (22*k)) := by
  induction k with
  | zero =>
    intro x hx _
    let _ : NeZero x := ⟨by omega⟩
    change extremal (Fin 1) (Fin x) ≤ _
    rw [extremal_subsingleton_zero]
    positivity
  | succ k ih =>
    have q := step ih
    rw [combine,←Nat.mul_succ] at q
    exact change_alphabet (Fintype.equivOfCardEq (by simp)) q

theorem depth_room (hx : 100 ≤ x) (hn : n+1 ≤ x) :
    bank identity (22*n) (P x) ≤ Windows.jump 1 x := by
  have k := Nat.mul_le_mul_right x hx
  rw [←sq] at k
  have le : 22*n+2 ≤ count x :=
    (show 22*n+2 ≤ x^2 by omega).trans (many hx)
  have h := P_bank (x := x) identity (by omega : 1 ≤ 22*n+1)
  have b : bank identity (22*n) (P x) ≤ bank identity (22*n+2) x :=
    payBank h (Nat.le_succ _)
  rw [Windows.jump_eq]
  have eq := congrArg (fun F : Size => F x) (bank_eq identity (count x))
  exact b.trans ((bank_mono identity le x).trans_eq eq)

theorem extremal_below (α : Type) [Fintype α] [Nonempty α]
    (hx : 100 ≤ x) (ha : Fintype.card α ≤ x) (he : (x:ℝ)⁻¹ ≤ δ)
    (hn : Windows.jump 1 x ≤ n) :
    extremal α (Fin n) < δ := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := α)).ne'
  have e : Fin (k+1) ≃ α := Fintype.equivOfCardEq (by simp [hk])
  have a := change_alphabet e (induction_fin k)
  have m := a (P x) (hx.trans (P.grows x)) (ha.trans (P.grows x))
  have cap := (depth_room hx (hk.symm.le.trans ha)).trans hn
  refine ((ext_le α cap).trans m).trans_lt ?_
  linarith only [he,inv_pay hx (le_refl _),inv_pos_of hx]

theorem density_line (α : Type) [Fintype α] [Nonempty α]
    (hx : 100 ≤ x) (ha : Fintype.card α ≤ x) (he : (x:ℝ)⁻¹ ≤ δ)
    (hn : Windows.jump 1 x ≤ n) (S : Set (Word α (Fin n))) (dense : δ ≤ density S) :
    ∃ L : Line α (Fin n), ∀ a, L a ∈ S := by
  by_contra no
  have free : LineFree S := fun l hl => no ⟨l,hl⟩
  have hi := density_le_extremal free
  exact (not_lt_of_ge (dense.trans ((density_fintype_irrel _ _ S).le.trans hi)))
    (extremal_below α hx ha he hn)

#print axioms induction_fin
#print axioms depth_room
#print axioms extremal_below
#print axioms density_line
end ConcreteF.WordEst
