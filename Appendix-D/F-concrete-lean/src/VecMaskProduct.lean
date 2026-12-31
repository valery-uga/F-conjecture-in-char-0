import VecMaskCommon
import VecTreeLaw

/-! The independent-level law factors over all the places. -/

open Finset
open scoped Classical BigOperators
open ConcreteF.Final
noncomputable section
namespace ConcreteF.TriEnergy.Tree
variable {S : Type*} [Fintype S] {N : ℕ}

theorem mask_product_mean (f : S → Fin (3*N) → ℝ) :
    wgt (separateLevels S N) (fun x => ∏ v, f v (x v)) =
      ∏ v, wgt (commonLevels N) (f v) := by
  unfold wgt separateLevels
  simp only [← prod_mul_distrib]
  exact (Fintype.prod_sum (κ := fun _ : S => Fin (3*N))
    (fun v a => commonLevels N a * f v a)).symm

theorem mask_product_av (f : S → Fin (3*N) → Fin (3*N) → Fin (3*N) → ℝ) :
    av (separateLevels S N) (separateLevels S N) (separateLevels S N)
      (fun x y z => ∏ v, f v (x v) (y v) (z v)) =
      ∏ v, av (commonLevels N) (commonLevels N) (commonLevels N) (f v) := by
  unfold av
  have step (x y : S → Fin (3*N)) := mask_product_mean (fun v => f v (x v) (y v))
  have step' (x : S → Fin (3*N)) := mask_product_mean (fun v j =>
    wgt (commonLevels N) (f v (x v) j))
  simp_rw [step,step']
  exact mask_product_mean (fun v i => wgt (commonLevels N)
    (fun j => wgt (commonLevels N) (f v i j)))

private def matchWin (L : Finset S) (v : S) (a b c : Fin (3*N)) : ℝ :=
  if v ∈ L then flag (wins a b c) else flag (¬wins a b c)

private theorem mask_match (L : Finset S) (x y z : S → Fin (3*N)) :
    flag (mask (fun (v : S) a => a v) x y z = L) =
      ∏ v, matchWin L v (x v) (y v) (z v) := by
  let M := mask (fun (v : S) (a : S → Fin (3*N)) => a v) x y z
  have e (v : S) : v ∈ M ↔ wins (x v) (y v) (z v) := by simp [M,mask]
  by_cases h : M = L
  · rw [flag_true h]
    symm
    refine prod_eq_one fun v _ => ?_
    by_cases a : v ∈ L
    · rw [matchWin,if_pos a,flag_true ((e v).mp (h.symm ▸ a))]
    · rw [matchWin,if_neg a,flag_true (mt (e v).mpr (show v ∉ M by rwa [h]))]
  rw [flag_false h]
  have diff : ∃ v, ¬(v ∈ M ↔ v ∈ L) := by
    by_contra! a
    exact h (Finset.ext a)
  obtain ⟨v,hv⟩ := diff
  rw [e] at hv
  symm
  refine prod_eq_zero (mem_univ v) ?_
  by_cases a : v ∈ L
  · rw [matchWin,if_pos a,flag_false (by tauto)]
  · rw [matchWin,if_neg a,flag_false (by tauto)]

omit [Fintype S] in
private theorem matchWin_av (hN : 0 < N) (L : Finset S) (v : S) :
    av (commonLevels N) (commonLevels N) (commonLevels N) (matchWin L v) =
      if v ∈ L then (1/3:ℝ) else 2/3 := by
  have h := wins_third hN
  by_cases hv : v ∈ L
  · simpa only [matchWin,if_pos hv,av] using h
  have hp := commonLevels_law hN
  simp only [av,matchWin,if_neg hv,flag_not,wgt_sub,hp.const] at h ⊢
  rw [h]
  norm_num

theorem mask_probability (hN : 0 < N) (L : Finset S) :
    av (separateLevels S N) (separateLevels S N) (separateLevels S N)
      (fun x y z => flag (mask (fun (v : S) a => a v) x y z = L)) =
      (1/3:ℝ)^L.card * (2/3:ℝ)^(Fintype.card S - L.card) := by
  simp_rw [mask_match]
  rw [mask_product_av (matchWin L)]
  simp_rw [matchWin_av hN L]
  let f : S → ℝ := fun v => if v ∈ L then 1/3 else 2/3
  change ∏ v, f v = _
  rw [← prod_sdiff (subset_univ L)]
  have first : ∏ v ∈ univ \ L, f v = (2/3:ℝ)^(Fintype.card S - L.card) := by
    rw [prod_congr (s₂ := univ \ L) (g := fun _ => (2/3:ℝ)) rfl
      (fun _ hv => if_neg ((mem_sdiff.mp hv).2))]
    rw [prod_const,card_sdiff_of_subset (subset_univ L),card_univ]
  have second : ∏ v ∈ L, f v = (1/3:ℝ)^L.card := by
    rw [prod_congr (s₂ := L) (g := fun _ => (1/3:ℝ)) rfl (fun _ hv => if_pos hv)]
    rw [prod_const]
  rw [first,second,mul_comm]

theorem mask_independent (S : Type*) [Fintype S] (hN : 0 < N) (f : Finset S → ℝ) :
    av (separateLevels S N) (separateLevels S N) (separateLevels S N)
      (fun x y z => f (mask (fun (v : S) a => a v) x y z)) =
      ∑ L : Finset S, (1/3:ℝ)^L.card * (2/3:ℝ)^(Fintype.card S - L.card) * f L := by
  have e (x y z : S → Fin (3*N)) :
      f (mask (fun (v : S) a => a v) x y z) = ∑ L : Finset S,
        flag (mask (fun (v : S) a => a v) x y z = L) * f L := by
    simp only [flag,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,mem_univ,if_true]
  simp_rw [e]
  unfold av
  simp_rw [wgt_sum]
  refine sum_congr rfl fun L _ => ?_
  simp only [wgt_mul]
  exact congrArg (fun t => t * f L) (mask_probability hN L)

#print axioms mask_probability
#print axioms mask_independent
end ConcreteF.TriEnergy.Tree
