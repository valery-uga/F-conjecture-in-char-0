import WordSpace
import WordPacking

/-!
# Simultaneous partitioning within a specified block length

The partition refinement induction is adapted from partition_list
in DensityHalesJewett (Jan Hubička et al., Apache 2.0, as included in
FullProof). Each ambient block size is bounded here before the next
letter is considered.
-/
open scoped Classical
open DensityHalesJewett Combinatorics
open ExplicitCurve
noncomputable section
namespace ConcreteF.WordEst
set_option maxHeartbeats 1400000
set_option maxRecDepth 3800
variable {α : Type} [Fintype α] [Nonempty α] {A : Size} {x d : ℕ} {ε : ℝ}

theorem one_partition (h : Bound α A) (hx : 100 ≤ x) (ha : Fintype.card α ≤ x)
    (hd : d ≤ x) (he : (x:ℝ)⁻¹ ≤ ε) :
    ∀ (J : Type) [Fintype J], bank A 12 x ≤ Fintype.card J →
      ∀ (β : α) (D : Set (Word (Option α) J)), Insensitive β D →
      ∃ n : ℕ, ∃ T : Fin n → Subspace (Fin d) (Option α) J,
        Partition T ε ∧ ∀ i, (∀ u, T i u ∈ D) ∨ (∀ u, T i u ∉ D) := by
  have g := P.grows x
  have ey : (P x:ℝ)⁻¹ ≤ ε/2/2 := by
    linarith only [he, inv_pay hx (le_refl _),inv_pos_of hx]
  obtain ⟨s,hs,sp⟩ := spaces h (hd.trans g) (hx.trans g) (ha.trans g)
  have sy : s ≤ bank A 8 x := hs.trans
    (payBank (P_bank A (by decide : 1 ≤ 7)) (le_refl _))
  have yx : P x ≤ bank A 8 x := P_bank A (by decide)
  have zy : P (P (bank A 8 x)) ≤ bank A 12 x :=
    payP (payP (le_refl (bank A 8 x)))
  have py := g.trans yx
  have test : ∀ S : Set (Word α (Fin s)), SubspaceFree (Fin d) S → density S ≤ ε/2/2 :=
    fun S free => (sp S free).trans ey
  intro J inst hJ
  exact single (hx.trans py) (ha.trans py) sy ((inv_mono hx py).trans he) test J (zy.trans hJ)

theorem many_partitions (h : Bound α A) (bs : List α) (hx : 100 ≤ x)
    (ha : Fintype.card α ≤ x) (hd : d ≤ x) (he : (x:ℝ)⁻¹ ≤ ε) :
    ∀ (J : Type) [Fintype J], repeatFn (bank A 13).eval (bs.length+1) x ≤ Fintype.card J →
      ∀ D : α → Set (Word (Option α) J), (∀ β ∈ bs, Insensitive β (D β)) →
      ∃ n : ℕ, ∃ T : Fin n → Subspace (Fin d) (Option α) J,
        Partition T ε ∧ ∀ t β, β ∈ bs →
          (∀ u, T t u ∈ D β) ∨ (∀ u, T t u ∉ D β) := by
  classical
  induction bs generalizing x d ε with
  | nil =>
    intro J inst hJ D _
    have room : bank A 12 x ≤ Fintype.card J :=
      (bank_mono A (by decide : 12 ≤ 13) x).trans hJ
    obtain ⟨n,T,q,_⟩ := one_partition h hx ha hd he J room (Classical.arbitrary α) Set.univ
      (by intro _ _ _; simp)
    exact ⟨n,T,q,by simp⟩
  | cons β bs ih =>
    have g := P.grows x
    have ey : (P x:ℝ)⁻¹ ≤ ε/2 := by
      linarith only [he, inv_pay hx (le_refl _),inv_pos_of hx]
    let l := bank A 12 (P x)
    have hl : l ≤ bank A 13 x :=
      payBank (P_bank A (by decide : 1 ≤ 12)) (le_refl _)
    have eq := P_bank (x := x) A (by decide : 1 ≤ 13)
    have q := g.trans eq
    have h1 := one_partition h (hx.trans g) (ha.trans g) (hd.trans g) ey
    have hN := ih (hx.trans q) (ha.trans q) hl ((inv_mono (hx.trans g) eq).trans ey)
    intro J inst hJ D hD
    have bound : repeatFn (bank A 13).eval (bs.length+1) (bank A 13 x) ≤ Fintype.card J := by
      rw [repeat_forward]
      exact hJ
    obtain ⟨n,T,hT,hconst⟩ := hN J bound D (fun γ hγ => hD γ (List.mem_cons_of_mem _ hγ))
    have hlocal (t : Fin n) : ∃ m : ℕ, ∃ U : Fin m → Subspace (Fin d) (Option α) (Fin l),
        Partition U (ε/2) ∧ ∀ i, (∀ u, T t (U i u) ∈ D β) ∨
          (∀ u, T t (U i u) ∉ D β) :=
      h1 (Fin l) (Fintype.card_fin l).symm.le β {v | T t v ∈ D β}
        (insensitive_pullback (T t) (hD β (by simp)))
    choose m U hU hUc using hlocal
    have pos := (inv_pos_of hx).trans_le he
    obtain ⟨k,V,hV,hVc⟩ := partition_refine T hT (show 0 ≤ ε/2 by positivity) m U hU
    rw [show ε/2+ε/2 = ε by ring] at hV
    refine ⟨k,V,hV,?_⟩
    intro v γ hγ
    obtain ⟨t,i,hvi⟩ := hVc v
    rw [hvi]
    rcases List.mem_cons.mp hγ with rfl | hm
    · simpa only [composeSpace_apply] using hUc t i
    · rcases hconst t γ hm with hp | hn
      · exact Or.inl (fun u => by simpa only [composeSpace_apply] using hp (U t i u))
      · exact Or.inr (fun u => by simpa only [composeSpace_apply] using hn (U t i u))

theorem simultaneous (h : Bound α A) (hx : 100 ≤ x) (ha : Fintype.card α ≤ x)
    (hd : d ≤ x) (he : (x:ℝ)⁻¹ ≤ ε) (J : Type) [Fintype J] (hJ : bank A 14 x ≤ Fintype.card J) :
    ∀ D : α → Set (Word (Option α) J), (∀ β, Insensitive β (D β)) →
      ∃ n : ℕ, ∃ T : Fin n → Subspace (Fin d) (Option α) J,
        Partition T ε ∧ ∀ t β, (∀ u, T t u ∈ D β) ∨ (∀ u, T t u ∉ D β) := by
  let bs := (Finset.univ : Finset α).toList
  have k : bs.length + 1 ≤ count x := by
    simpa only [bs,Finset.length_toList,Finset.card_univ] using
      (Nat.succ_le_succ ha).trans (count_ge x)
  intro D hD
  obtain ⟨n,T,hT,hc⟩ := many_partitions h bs hx ha hd he J
    ((pay _ k).trans hJ) D (fun β _ => hD β)
  exact ⟨n,T,hT,fun t β => hc t β (by simp [bs])⟩

#print axioms one_partition
#print axioms simultaneous
end ConcreteF.WordEst
