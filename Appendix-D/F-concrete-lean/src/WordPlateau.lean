import WordBudget

/-!
# A finite substitute for the limiting density in random sections

Fix q and a word space of cardinality w on a block of length m.
Among q w successive blocks of this length, one drop of extremal
density is at most 1/(q w). The finite nearly_uniform_sections lemma
of DensityHalesJewett in FullProof then costs at most 1/q in each
one-word probability.
-/
open scoped Classical
open DensityHalesJewett Combinatorics
open ExplicitCurve
noncomputable section
namespace ConcreteF.WordEst
set_option maxHeartbeats 950000
set_option maxRecDepth 3000

theorem flat_step {n : ℕ} (hn : 0 < n) (f : ℕ → ℝ)
    (lo : ∀ j, 0 ≤ f j) (hi : f 0 ≤ 1) :
    ∃ i < n, f i ≤ f (i+1) + (n:ℝ)⁻¹ := by
  by_contra! drop
  have iter (i : ℕ) (p : i < n) : f (i+1) + ((i:ℝ)+1)*(n:ℝ)⁻¹ < f 0 := by
    induction i with
    | zero => simpa using drop 0 p
    | succ i ih =>
      have b := ih (Nat.lt_of_succ_lt p)
      push_cast
      linarith only [b,drop (i+1) p]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have b := iter m (Nat.lt_succ_self m)
  rw [←Nat.cast_succ,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')] at b
  linarith only [b,lo (m+1),hi]

theorem flat_size (A : Size) {q : ℕ} (h : 0 < q) (f : ℕ → ℝ)
    (lo : ∀ j, 0 ≤ f j) (hi : ∀ j, f j ≤ 1) :
    ∃ d, q ≤ d ∧ A d ≤ up A q ∧ f d ≤ f (A d)+(q:ℝ)⁻¹ := by
  obtain ⟨i,lt,e⟩ := flat_step h (fun i => f (repeatFn A.eval i q))
    (fun _ => lo _) (hi _)
  exact ⟨_,repeat_size_grows A q i,pay A (m:=i+1) (Nat.le_trans (Nat.succ_le_of_lt lt) ((Nat.le_succ q).trans (count_ge q))),e⟩

variable {α I : Type} [Fintype α] [Nonempty α] [Fintype I]

theorem ext_le {m n : ℕ} (α : Type) [Fintype α] [Nonempty α] (le : m ≤ n) :
    extremal α (Fin n) ≤ extremal α (Fin m) :=
  extremal_card_mono (by simpa using le)

theorem ext_sum (α I : Type) [Fintype α] [Nonempty α] [Fintype I] (r : ℕ) :
    extremal α (I ⊕ Fin r) = extremal α (Fin ((Fintype.card I)+r)) :=
  extremal_equiv (Fintype.equivOfCardEq (by simp))

def sectionCost (α I : Type) [Fintype α] [Fintype I] (q : ℕ) :=
  (q * Fintype.card (Word α I))*Fintype.card I

theorem given_block {j n : ℕ} {ρ ε : ℝ}
    (e : ρ = extremal α (I ⊕ Fin j))
    (base : extremal α (Fin n) ≤ ρ)
    (clos : extremal α (Fin j) ≤ ρ + ε / Fintype.card (Word α I)) :
    ∃ B : Word α (Fin j) → Set (Word α I), (∀ r, LineFree (B r)) ∧
      ∀ w, extremal α (Fin n) - ε ≤ prob (fun r => w ∈ B r) := by
  have hf := extremalSet_free α (I ⊕ Fin j)
  have low : ρ ≤ density (extremalSet α (I ⊕ Fin j)) := by
    rw [e]
    exact (density_fintype_irrel _ _ _).le
  have top (B : Set (Word α (Fin j))) (free : LineFree B) :
      density B ≤ extremal α (Fin j) :=
    (density_fintype_irrel _ _ B).le.trans (density_le_extremal free)
  have card_eq {X : Type} (i l : Fintype X) :
      (@Fintype.card X i : ℝ) = @Fintype.card X l := by rw [Subsingleton.elim i l]
  have q := nearly_uniform_sections (α := α) (ι := I) (κ := Fin j) (ρ := ρ) (ε := ε)
    (a := extremal α (Fin j)) hf (low.trans (density_fintype_irrel _ _ _).le)
    (fun S g => (density_fintype_irrel _ _ S).le.trans (top S g))
    (clos.trans_eq (congrArg (fun r => ρ + ε/r) (card_eq _ _)))
  obtain ⟨B,hB,w⟩ := q
  exact ⟨B,hB,fun x => (sub_le_sub base (le_refl ε)).trans
    ((w x).trans (prob_fintype_irrel _ _ _).le)⟩

theorem sections {q n : ℕ} (h : 0 < q) (room : sectionCost α I q ≤ n) :
    ∃ (j : ℕ) (B : Word α (Fin j) → Set (Word α I)), (∀ r, LineFree (B r)) ∧
      ∀ w, extremal α (Fin n) - (q:ℝ)⁻¹ ≤ prob (fun r => w ∈ B r) := by
  let b := Fintype.card I
  let N := q * Fintype.card (Word α I)
  have hn : 0 < N := Nat.mul_pos h Fintype.card_pos
  obtain ⟨i,hi,small⟩ := flat_step hn (fun i => extremal α (Fin (i*b)))
    (fun _ => extremal_nonneg _ _) (extremal_le_one _ _)
  let j := i*b
  let ρ := extremal α (Fin ((i+1)*b))
  have e : ρ = extremal α (I ⊕ Fin j) := by
    rw [ext_sum]
    unfold ρ j b
    rw [Nat.succ_mul,Nat.add_comm]
  have clos : extremal α (Fin j) ≤ ρ + (q:ℝ)⁻¹/Fintype.card (Word α I) := by
    change extremal α (Fin j) ≤ ρ + (N:ℝ)⁻¹ at small
    simpa only [N,Nat.cast_mul,mul_inv,div_eq_mul_inv] using small
  have mn : (i+1)*b ≤ n := (Nat.mul_le_mul_right b (Nat.succ_le_of_lt hi)).trans room
  exact ⟨j,given_block e (ext_le _ mn) clos⟩

#print axioms flat_step
#print axioms flat_size
#print axioms sections
end ConcreteF.WordEst
