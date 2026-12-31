import VecMaskBase

/-! Exact cyclic balancing of the mask in the common-level experiment. -/
open Finset
open scoped Classical BigOperators
open ConcreteF.Final
noncomputable section
namespace ConcreteF.TriEnergy.Tree

variable {N : ℕ}

private def delta (a b c : Fin (3*N)) : ℝ :=
  if b = c then if a = b then 3 * flag (a.val < N) - 1 else 0 else 0

private theorem cycle (a b c : Fin (3*N)) :
    flag (wins a b c) + flag (wins b c a) + flag (wins c a b) = 1 + delta a b c := by
  by_cases all : a = b ∧ b = c
  · obtain ⟨rfl,rfl⟩ := all
    simp only [wins,lt_self_iff_false,false_and,true_and,false_or,delta,if_true]
    ring
  have left : wins a b c ↔ (a > b ∧ c ≤ a) := by unfold wins; omega
  have mid : wins b c a ↔ (b > c ∧ a ≤ b) := by unfold wins; omega
  have right : wins c a b ↔ (c > a ∧ b ≤ c) := by unfold wins; omega
  have zero : delta a b c = 0 := by unfold delta; split_ifs <;> first | omega | rfl
  rw [zero,add_zero,left,mid,right]
  unfold flag
  split_ifs <;> first | omega | norm_num

private theorem n_first (N : ℕ) :
    (univ.filter (fun a : Fin (3*N) => a.val < N)).card = N := by
  refine Eq.trans ?_ ((Finset.card_univ (α := Fin N)).trans (Fintype.card_fin N))
  apply card_bij (fun i hi => (⟨i.val,(mem_filter.mp hi).2⟩ : Fin N))
  · exact fun _ _ => mem_univ _
  · exact fun _ _ _ _ eq => Fin.ext (congrArg (fun a : Fin N => a.val) eq)
  · intro j _
    exact ⟨⟨j.val,by omega⟩,mem_filter.mpr ⟨mem_univ _,j.isLt⟩,rfl⟩

private theorem centered (N : ℕ) :
    (∑ a : Fin (3*N), (3 * flag (a.val < N) - 1 : ℝ)) = 0 := by
  rw [sum_sub_distrib,← Finset.mul_sum]
  have ss : (∑ i : Fin (3*N), flag (i.val < N)) = (N:ℝ) := by
    refine Eq.trans ?_ (congrArg (Nat.cast : ℕ → ℝ) (n_first N))
    rw [← Finset.sum_boole]
    apply sum_congr rfl
    intro i _
    by_cases h : i.val < N <;> simp [h]
  rw [ss,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

private theorem mean_delta (N : ℕ) :
    av (commonLevels N) (commonLevels N) (commonLevels N) delta = 0 := by
  simp only [av,wgt,delta,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  simp only [commonLevels,← Finset.mul_sum,centered,mul_zero]

theorem wins_third (hN : 0 < N) :
    av (commonLevels N) (commonLevels N) (commonLevels N)
      (fun a b c => flag (wins a b c)) = 1/3 := by
  let p := commonLevels N
  have h := commonLevels_law hN
  have q1 := av_rotate p p p (fun a b c => flag (wins a b c))
  have q2 := av_rotate p p p (fun a b c => flag (wins c a b))
  have sum : av p p p (fun a b c =>
       flag (wins a b c) + flag (wins b c a) + flag (wins c a b)) =
      av p p p (fun a b c => 1 + delta a b c) := by
    simp only [cycle]
  have z := mean_delta N
  simp only [p,av,wgt_add,h.const] at sum z q1 q2 ⊢
  linarith only [sum,z,q1,q2]

theorem mask_common (S : Type*) [Fintype S] (hN : 0 < N) (f : Finset S → ℝ) :
    av (commonLevels N) (commonLevels N) (commonLevels N)
       (fun a b c => f (mask (fun (_ : S) x => x) a b c)) =
      (1/3:ℝ)*f univ + 2/3*f ∅ := by
  have eq (a b c : Fin (3*N)) :
      f (mask (fun (_ : S) x => x) a b c) =
        f ∅ + flag (wins a b c) * (f univ - f ∅) := by
    by_cases h : wins a b c <;> simp [mask,h]
  have hp := commonLevels_law hN
  have w := wins_third hN
  simp only [eq,av,wgt_add,wgt_mul,hp.const] at w ⊢
  rw [w]
  ring

#print axioms wins_third
#print axioms mask_common
end ConcreteF.TriEnergy.Tree
