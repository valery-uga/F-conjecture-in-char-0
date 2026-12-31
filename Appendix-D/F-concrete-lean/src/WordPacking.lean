import MainTheorem
import StarsScalarCost

/-!
# A quantitative partition for one insensitive set

Adapted from DensityHalesJewett/BlockBounds.lean and
DensityHalesJewett/PartitionConstruction.lean by Jan Hubička et al.,
Apache 2.0, revision c7fc08a7863f5dabe43d0f9f46a7eb10d428e6ba.
See the included FullProof.lean and DHJ-LICENSE. The choice of a block
count below replaces the qualitative choice by a uniform numerical bound.
-/
open scoped Classical
open DensityHalesJewett Combinatorics
open ExplicitCurve (P)
noncomputable section
namespace ConcreteF.WordEst
set_option maxHeartbeats 1000000
set_option maxRecDepth 3600

private theorem tile_error {x n : ℕ} {p ε : ℝ} (hx : 0 < x)
    (he : (x:ℝ)⁻¹ ≤ ε) (hp : 0 ≤ p) (hp' : p ≤ 1) (hn : 1 ≤ (n:ℝ)*p) :
    (1-p)^(4*x*n) ≤ ε/2/2 := by
  let j := 4*x*n
  have hf := pow_nonneg (sub_nonneg.mpr hp') j
  have estimate : (1+(j:ℝ)*p)*(1-p)^j ≤ 1 := by
    calc
      _ ≤ (1+p)^j * (1-p)^j :=
        mul_le_mul_of_nonneg_right (one_add_mul_le_pow (show -2 ≤ p by linarith) j) hf
      _ = ((1+p)*(1-p))^j := (mul_pow _ _ _).symm
      _ ≤ 1 := pow_le_one₀ (mul_nonneg (by linarith) (by linarith))
        (by nlinarith [sq_nonneg p])
  have l : 4*(x:ℝ) ≤ 1+(j:ℝ)*p := by
    unfold j
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hn (show 0 ≤ 4*(x:ℝ) by positivity)]
  have short := (mul_le_mul_of_nonneg_right l hf).trans estimate
  have x0 : 0 < (x:ℝ) := Nat.cast_pos.mpr hx
  have e : (1-p)^j ≤ (x:ℝ)⁻¹/2/2 := by
    rw [le_div_iff₀ (by norm_num),le_div_iff₀ (by norm_num),← one_div,le_div_iff₀ x0]
    linarith only [short]
  exact e.trans (by gcongr)

private theorem tile_lower (α : Type) [Fintype α] [Nonempty α] (I : Type) [Fintype I] :
    1 ≤ (Fintype.card (Word (Option α) I) : ℝ)*pureProbability α I := by
  let S := Finset.univ.filter (fun x : Word (Option α) I =>
    x ∈ Set.range (embedOld : Word α I → _))
  have h : S.Nonempty := ⟨embedOld (fun _ => Classical.arbitrary α),by simp [S]⟩
  have pos : 0 < (Fintype.card (Word (Option α) I) : ℝ) := by positivity
  rw [pureProbability,prob_eq_card,mul_div_cancel₀ _ pos.ne']
  exact_mod_cast (show 1 ≤ S.card from Finset.card_pos.mpr h)

private theorem tile_prob_le (α : Type) [Fintype α] (I : Type) [Fintype I] :
    pureProbability α I ≤ 1 := prob_le_one _

private theorem tile_count {α : Type} [Fintype α] {x s : ℕ}
    (hx : 100 ≤ x) (ha : Fintype.card α ≤ x) (hs : s ≤ x) :
    4*x*Fintype.card (Word (Option α) (Fin s))*Fintype.card (Fin s) ≤ P (P x) := by
  have w : Fintype.card (Word (Option α) (Fin s)) ≤ P x := by
    simp only [Word,Fintype.card_fun,Fintype.card_option,Fintype.card_fin]
    calc
      _ ≤ (2^x)^s := Nat.pow_le_pow_left
        ((Nat.succ_le_succ ha).trans (Nat.lt_two_pow_self (n := x))) _
      _ ≤ (2^x)^x := Nat.pow_le_pow_right (by positivity) hs
      _ = 2^(x^2) := by rw [← pow_mul,sq]
      _ ≤ 2^(x^20) := Nat.pow_le_pow_right (by decide)
        (Nat.pow_le_pow_right (by omega) (by decide))
      _ ≤ 2^(2^(x^20)) := Nat.lt_two_pow_self.le
      _ ≤ P x := Nat.lt_two_pow_self.le
  rw [Fintype.card_fin]
  have g := P.grows x
  refine (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (show 4 ≤ P x by omega) g) w)
    (hs.trans g)).trans ?_
  rw [show P x*P x*P x*P x = (P x)^4 by ring]
  exact Row.Sc.pow_le_P (hx.trans g) (by decide)

theorem single {α : Type} [Fintype α] [Nonempty α] {x s d : ℕ} {ε : ℝ}
    (hx : 100 ≤ x) (ha : Fintype.card α ≤ x) (hs : s ≤ x) (he : (x:ℝ)⁻¹ ≤ ε)
    (ht : ∀ S : Set (Word α (Fin s)), SubspaceFree (Fin d) S → density S ≤ ε/2/2) :
    ∀ (J : Type) [Fintype J], P (P x) ≤ Fintype.card J →
      ∀ (β : α) (D : Set (Word (Option α) J)), Insensitive β D →
      ∃ n : ℕ, ∃ T : Fin n → Subspace (Fin d) (Option α) J,
        Partition T ε ∧ ∀ t, (∀ u, T t u ∈ D) ∨ (∀ u, T t u ∉ D) := by
  intro J inst hJ β D hD
  have pos : 0 < x := by omega
  have eps := lt_of_lt_of_le (inv_pos.mpr (Nat.cast_pos.mpr pos)) he
  have card_eq {X : Type} (i j : Fintype X) :
      (@Fintype.card X i : ℝ) = @Fintype.card X j := by rw [Subsingleton.elim i j]
  have lower : 1 ≤ (Fintype.card (Word (Option α) (Fin s)) : ℝ)*pureProbability α (Fin s) :=
    (tile_lower α (Fin s)).trans_eq
      (congrArg (fun z : ℝ => z*pureProbability α (Fin s)) (card_eq _ _))
  have decay := tile_error pos he (pureProbability_pos α (Fin s)).le
    (tile_prob_le α (Fin s)) lower
  have pack (A : Set (Word (Option α) J)) (hA : Insensitive β A) :
      ∃ F, PackingFamily (Fin d) A F ∧ density (Residual A F) ≤ ε/2 := by
    obtain ⟨F,ok,loss⟩ := packing_blocks (η := Fin d) (I := Fin s) β
      (by linarith only [eps] : 0 ≤ ε/2/2)
      (fun S free => (density_fintype_irrel _ _ S).le.trans (ht S free))
      (4*x*Fintype.card (Word (Option α) (Fin s))) J ((tile_count hx ha hs).trans hJ) A hA
    exact ⟨F,ok,loss.trans ((add_le_add (le_refl (ε/2/2)) decay).trans_eq
      (show ε/2/2+ε/2/2 = ε/2 by ring))⟩
  obtain ⟨n,T,part,mono⟩ :=
    partition_one D (pack D hD) (pack Dᶜ (insensitive_compl hD))
  rw [show ε/2+ε/2 = ε by ring] at part
  exact ⟨n,T,part,mono⟩

#print axioms single
end ConcreteF.WordEst
