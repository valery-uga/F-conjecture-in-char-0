import WordBudget

/-!
# The multidimensional step with a bound on the block length

Uses the finite multidimensional lemma of DensityHalesJewett in
FullProof (Jan Hubička et al., Apache 2.0). This version keeps the
cardinality of every added block under the same explicit iteration.
-/
open scoped Classical
open DensityHalesJewett Combinatorics
open ExplicitCurve
noncomputable section
namespace ConcreteF.WordEst
set_option maxHeartbeats 1300000
set_option maxRecDepth 3500
variable {α : Type} [Fintype α] [Nonempty α] {A : Size} {x : ℕ}

theorem ratio_le {I : Type} [Fintype I] (α : Type) [Fintype α] [Nonempty α] :
    (Fintype.card (Line α I):ℝ) / Fintype.card (Word α I) ≤ Fintype.card (Line α I) :=
  div_le_self (Nat.cast_nonneg _) (by exact_mod_cast Fintype.card_pos)

theorem space_price (A : Size) (hx : 100 ≤ x) (ha : Fintype.card α ≤ x) :
    (P x:ℝ)⁻¹ + (Fintype.card (Line α (Fin (A (P x)))):ℝ) /
      Fintype.card (Word α (Fin (A (P x)))) * (bank A 6 x:ℝ)⁻¹ ≤ (x:ℝ)⁻¹ := by
  have ll := (P.grows x).trans (A.grows _)
  have cap : A (P x) ≤ bank A 2 x := payA (P_bank A (le_refl 1))
  have words : P (A (P x)) ≤ bank A 4 x := payP cap
  have hh := lines_le (hx.trans ll) (ha.trans ll)
    (Fintype.card_fin (A (P x))).le
  have q := (pair_room hx hh (ll.trans (P.grows _))).trans (payP words)
  have h := half hx q (hx.trans ((bank A 6).grows _))
  have cmp : (Fintype.card (Line α (Fin (A (P x)))):ℝ) /
      Fintype.card (Word α (Fin (A (P x)))) ≤ Fintype.card (Line α (Fin (A (P x)))) :=
    div_le_self (Nat.cast_nonneg _) (by exact_mod_cast Fintype.card_pos)
  have main := (mul_le_mul_of_nonneg_right cmp
    (show 0 ≤ (bank A 6 x:ℝ)⁻¹ by positivity)).trans h
  refine (add_le_add (inv_pay hx (le_refl _)) main).trans ?_
  linarith only [inv_pos_of hx]

theorem space_length {d s : ℕ} (hx : 100 ≤ x)
    (hs : s ≤ repeatFn (bank A 6).eval (2*d) (bank A 6 x)) :
    A (P x)+s ≤ repeatFn (bank A 6).eval (2*(d+1)) x := by
  have l : A (P x) ≤ bank A 2 x := payA (P_bank A (le_refl 1))
  have r := (bank_mono A (by decide : 2 ≤ 6) x).trans
    (repeat_size_grows (bank A 6) (bank A 6 x) (2*d))
  let z := repeatFn (bank A 6).eval (2*d) (bank A 6 x)
  have q : 100 ≤ z := (hx.trans ((bank A 6).grows x)).trans
    (repeat_size_grows (bank A 6) _ _)
  have res : A (P x)+s ≤ bank A 6 z :=
    (Nat.add_le_add (l.trans r) hs).trans ((twice q).trans (P_bank A (by decide)))
  unfold z at res
  rw [repeat_forward (bank A 6).eval (2*d) x] at res
  rw [Nat.mul_succ]
  exact res

theorem spaces_raw (h : Bound α A) (d : ℕ) (hx : 100 ≤ x) (ha : Fintype.card α ≤ x) :
    ∃ s ≤ repeatFn (bank A 6).eval (2*d) x,
      ∀ B : Set (Word α (Fin s)), SubspaceFree (Fin d) B → density B ≤ (x:ℝ)⁻¹ := by
  induction d generalizing x with
  | zero =>
    refine ⟨0,Nat.zero_le _,fun B hB => ?_⟩
    rw [subspaceFree_zero_empty B hB]
    simp [density,prob,indicator]
  | succ d ih =>
    have g := (bank A 6).grows x
    obtain ⟨s,hs,sh⟩ := ih (hx.trans g) (ha.trans g)
    let I := Fin (A (P x))
    let J := Fin s
    let K := Fin (A (P x)+s)
    let e : I ⊕ J ≃ K := Fintype.equivOfCardEq (by simp [K,I,J])
    let f : Unit ⊕ Fin d ≃ Fin (d+1) := Fintype.equivOfCardEq (by simp [Nat.add_comm])
    have line (B : Set (Word α I)) (free : LineFree B) : density B ≤ (P x:ℝ)⁻¹ :=
      (density_fintype_irrel _ _ B).le.trans
        ((density_le_extremal free).trans (h _ (hx.trans (P.grows _)) (ha.trans (P.grows _))))
    have b := multidim_reindexed (α:=α) e f (a := (P x:ℝ)⁻¹)
      (b := (bank A 6 x:ℝ)⁻¹) (by positivity)
      (fun S free => (density_fintype_irrel _ _ S).le.trans (line S free))
      (fun S free => (density_fintype_irrel _ _ S).le.trans (sh S free))
    refine ⟨_,space_length hx hs,fun S no => ?_⟩
    have le := space_price A hx ha
    have card_eq {X : Type} (i j : Fintype X) :
        (@Fintype.card X i : ℝ) = @Fintype.card X j := by rw [Subsingleton.elim i j]
    refine (density_fintype_irrel _ _ S).le.trans ((b S no).trans (le_trans (le_of_eq ?_) le))
    exact congrArg (fun z : ℝ => (P x:ℝ)⁻¹ + z * (bank A 6 x:ℝ)⁻¹)
      (congrArg₂ (fun x y : ℝ => x/y) (card_eq _ _) (card_eq _ _))

theorem spaces (h : Bound α A) {d : ℕ} (hd : d ≤ x) (hx : 100 ≤ x)
    (ha : Fintype.card α ≤ x) :
    ∃ s ≤ bank A 7 x,
      ∀ B : Set (Word α (Fin s)), SubspaceFree (Fin d) B → density B ≤ (x:ℝ)⁻¹ := by
  obtain ⟨s,hs,good⟩ := spaces_raw h d hx ha
  exact ⟨s,hs.trans (pay (bank A 6) ((Nat.le_add_right _ 2).trans (cycle_room hd hx))),good⟩

#print axioms space_price
#print axioms spaces
end ConcreteF.WordEst
