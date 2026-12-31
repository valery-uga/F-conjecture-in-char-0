import FluctuationBase

/-!
# The variance estimate with independent finite scalars

Use three coordinates distinct from the row itself. Averaging the row's
own coordinate has no effect. This gives m² (m-1 choose 3) in place of
m² (m choose 4) in the error term.
-/
open scoped BigOperators Classical RealInnerProductSpace
open ConcreteF.Final ConcreteF.TriEnergy
open RationalSections.FourShifts
open Finset Function
noncomputable section
namespace ConcreteF.Fluct

universe u v w
variable {B : Type u} {I : Type v} {S : I → Type w}
  [Fintype B] [Fintype I] [∀ i, Fintype (S i)]

variable (q : ScalarLaws B S) (μ : B → ℝ)
  (hq : ∀ b i, IsLaw (q b i)) (hμ : ∀ b, 0 ≤ μ b)

/-- j, k and l are three different coordinates away from row i. -/
structure Apart (i j k l : I) : Prop where
  ji : j ≠ i
  ki : k ≠ i
  li : l ≠ i
  jk : j ≠ k
  jl : j ≠ l
  kl : k ≠ l

def avg3 (j k l : I) (f : Obs B S) := avg q j (avg q k (avg q l f))
def Ignores (i : I) (f : Obs B S) := ∀ b s a, f b (update s i a) = f b s
def Test (ε : ℝ) (x : I → Obs B S) : Prop :=
  ∀ i j k l, Apart i j k l → n2 q μ (avg3 q j k l (x i)) ≤ ε^2

theorem apart_exists (m : 4 ≤ Fintype.card I) (i : I) :
    ∃ j k l, Apart i j k l := by
  obtain ⟨J,_,hc,hi⟩ := four_exist (s := univ) (by simpa using m) (mem_univ i)
  have hj : (J.erase i).card = 3 := by rw [card_erase_of_mem hi,hc]
  obtain ⟨j,k,l,hjk,hjl,hkl,e⟩ := card_eq_three.mp hj
  have ex : i ∉ ({j,k,l} : Finset I) := e ▸ notMem_erase _ _
  simp only [mem_insert,mem_singleton,not_or] at ex
  exact ⟨j,k,l,Ne.symm ex.1,Ne.symm ex.2.1,Ne.symm ex.2.2,hjk,hjl,hkl⟩

include hq in
omit [Fintype B] [Fintype I] in
theorem avg_fixed {i : I} {f : Obs B S} (h : Ignores i f) : avg q i f = f := by
  funext b s
  simp only [avg,h b s]
  exact (hq b i).const _

include hq in
omit [Fintype B] in
theorem coord_fixed {i : I} {f : Obs B S} (h : Ignores i f) :
    coord q i (embed q μ f) = embed q μ f := by
  rw [coord_embed q μ hq,avg_fixed q hq h]

include hq in
theorem joint_coord (J : Finset I) {i : I} (hi : i ∈ J) (v : V B S) :
    joint (system q hq) J (coord q i v) = joint (system q hq) J v :=
  (commute_joint _ _ _ _).trans (RationalSections.Axes.fixed_after _ _ _ _ hi)

include hq hμ in
theorem joint_avg3 (J : Finset I) {j k l : I} (hj : j ∈ J) (hk : k ∈ J) (hl : l ∈ J)
    (f : Obs B S) :
    ‖joint (system q hq) J (embed q μ f)‖^2 ≤ n2 q μ (avg3 q j k l f) := by
  have e : joint (system q hq) J (embed q μ (avg3 q j k l f)) =
      joint (system q hq) J (embed q μ f) := by
    rw [avg3,← coord_embed q μ hq, joint_coord q hq _ hj,
      ← coord_embed q μ hq, joint_coord q hq _ hk,← coord_embed q μ hq,joint_coord q hq _ hl]
  rw [← e,← embed_norm q μ hq hμ]
  exact pow_le_pow_left₀ (norm_nonneg _) (joint_contract _ _ _) _

include hq hμ in
theorem cost3 {ε : ℝ} {x : I → Obs B S} (ht : Test q μ ε x) (i : I) :
    cost (system q hq) univ i (embed q μ (x i)) ≤
      (((Fintype.card I - 1).choose 3 : ℕ) : ℝ) * ε^2 := by
  have f (J : Finset I) (h : J ∈ powersetCard 3 (univ.erase i)) :
      ‖joint (system q hq) (insert i J) (embed q μ (x i))‖^2 ≤ ε^2 := by
    obtain ⟨sub,card⟩ := mem_powersetCard.mp h
    obtain ⟨j,k,l,hjk,hjl,hkl,rfl⟩ := card_eq_three.mp card
    have hn : ∀ a ∈ ({j,k,l} : Finset I), a ≠ i :=
      fun a ha => (mem_erase.mp (sub ha)).1
    have e : Apart i j k l :=
      ⟨hn _ (by simp),hn _ (by simp),hn _ (by simp),hjk,hjl,hkl⟩
    exact (joint_avg3 q μ hq hμ _ (by simp : j ∈ ({i,j,k,l} : Finset I))
      (by simp) (by simp) _).trans (ht i j k l e)
  unfold cost
  refine (sum_le_card_nsmul _ _ _ f).trans_eq ?_
  rw [nsmul_eq_mul, card_powersetCard, card_erase_of_mem (mem_univ _), card_univ]

include hq hμ in
/-- Finite product-space fluctuation inequality for arbitrary weighted
observations, including base-dependent scalar laws. -/
theorem variance_exact {ε : ℝ} (x : I → Obs B S)
    (hi : ∀ i, Ignores i (x i)) (ht : Test q μ ε x) :
    n2 q μ (∑ i, x i) ≤ 3 * (∑ i, n2 q μ (x i)) +
      (Fintype.card I : ℝ)^2 * (((Fintype.card I - 1).choose 3 : ℕ) : ℝ) * ε^2 := by
  have p := projection (system q hq) univ (fun i => embed q μ (x i))
    (fun i _ => coord_fixed q μ hq (hi i))
  rw [← map_sum, embed_norm q μ hq hμ] at p
  simp only [embed_norm q μ hq hμ,card_univ] at p
  have b := sum_le_card_nsmul univ _ _ (fun i _ => cost3 q μ hq hμ ht i)
  rw [card_univ,nsmul_eq_mul] at b
  refine p.trans (add_le_add le_rfl ?_)
  exact (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg _)).trans_eq (by ring)

include hq hμ in
theorem variance {ε : ℝ} (x : I → Obs B S)
    (hi : ∀ i, Ignores i (x i)) (ht : Test q μ ε x) :
    n2 q μ (∑ i, x i) ≤ 3 * (∑ i, n2 q μ (x i)) + (Fintype.card I : ℝ)^5 * ε^2 := by
  have h : (((Fintype.card I - 1).choose 3 : ℕ) : ℝ) ≤ (Fintype.card I : ℝ)^3 := by
    exact_mod_cast (Nat.choose_le_pow (Fintype.card I - 1) 3).trans
      (Nat.pow_le_pow_left (Nat.sub_le _ 1) 3)
  refine (variance_exact q μ hq hμ x hi ht).trans (add_le_add le_rfl ?_)
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans_eq (by ring)) (sq_nonneg _)

#print axioms variance_exact
#print axioms variance
end ConcreteF.Fluct
