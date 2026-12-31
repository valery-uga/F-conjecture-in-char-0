import VecMaskProduct

/-!
# Collision estimates for the common and independent masks

A single coordinate has uniform marginal on 3N levels. The estimate for
all places uses the sum of these bounds and makes no independence
assumption between the coordinates.
-/
open Finset
open scoped Classical BigOperators
open ConcreteF.Final
noncomputable section
namespace ConcreteF.TriEnergy.Tree

variable {N : ℕ} {S : Type*} [Fintype S]

theorem level_coordinate (hN : 0 < N) (i : S) (f : Fin (3*N) → ℝ) :
    wgt (separateLevels S N) (fun x => f (x i)) = wgt (commonLevels N) f := by
  let g := fun (v : S) (a : Fin (3*N)) => if v = i then f a else 1
  have prod (x : S → Fin (3*N)) : f (x i) = ∏ v, g v (x v) := by
    rw [prod_eq_single_of_mem i (mem_univ _)]
    · simp [g]
    · exact fun v _ hv => if_neg hv
  refine (wgt_congr _ prod).trans ((mask_product_mean g).trans ?_)
  rw [prod_eq_single_of_mem i (mem_univ _)]
  · simp [g]
  · intro v _ hv
    simp only [g,if_neg hv,(commonLevels_law hN).const]

private theorem level_collision (a : Fin (3*N)) :
    wgt (commonLevels N) (fun b => flag (a=b)) = (3*(N:ℝ))⁻¹ := by
  rw [wgt,sum_eq_single_of_mem a (mem_univ _)]
  · rw [flag_true rfl,mul_one]; rfl
  · intro b _ ne
    rw [flag_false ne.symm,mul_zero]

private theorem ties_scalar (hN : 0 < N) :
    av (commonLevels N) (commonLevels N) (commonLevels N)
       (fun a b c => flag (¬(a ≠ b ∧ a ≠ c ∧ b ≠ c))) ≤ 1/(N:ℝ) := by
  have hp := commonLevels_law hN
  have every (a b c : Fin (3*N)) :
      flag (¬(a ≠ b ∧ a ≠ c ∧ b ≠ c)) ≤
        flag (a=b) + flag (a=c) + flag (b=c) := by
    by_cases ab : a=b
    · rw [flag_true ab]
      exact (flag_le _).trans ((le_add_of_nonneg_right (flag_nn _)).trans
        (le_add_of_nonneg_right (flag_nn _)))
    by_cases ac : a=c
    · rw [flag_true ac]
      exact (flag_le _).trans ((le_add_of_nonneg_left (flag_nn _)).trans
        (le_add_of_nonneg_right (flag_nn _)))
    by_cases bc : b=c
    · rw [flag_true bc]
      exact (flag_le _).trans (le_add_of_nonneg_left (add_nonneg (flag_nn _) (flag_nn _)))
    simp [ab,ac,bc]
  refine (av_mono hp hp hp every).trans_eq ?_
  simp only [av,wgt_add,level_collision,hp.const]
  have hp' : (0:ℝ) < N := Nat.cast_pos.mpr hN
  field_simp
  ring

theorem ties_per_place {B : Type*} [Fintype B] {p : B → ℝ}
    (hp : IsLaw p) (hN : 0 < N) (rank : S → B → Fin (3*N))
    (marg : ∀ v f, wgt p (fun a => f (rank v a)) = wgt (commonLevels N) f)
    {t : ℝ} (bound : 4 * (Fintype.card S : ℝ) ≤ (N:ℝ) * t) :
    av p p p (fun a b c => flag (¬(∀ v, rank v a ≠ rank v b ∧
      rank v a ≠ rank v c ∧ rank v b ≠ rank v c))) ≤ t/4 := by
  let good := fun (v : S) (a b c : B) =>
    rank v a ≠ rank v b ∧ rank v a ≠ rank v c ∧ rank v b ≠ rank v c
  let bad := fun v a b c => flag (¬good v a b c)
  have pt (a b c : B) :
      flag (¬∀ v, good v a b c) ≤ ∑ v, bad v a b c := by
    by_cases ok : ∀ v, good v a b c
    · rw [flag_false (not_not.mpr ok)]
      exact sum_nonneg fun _ _ => flag_nn _
    obtain ⟨v,hv⟩ := not_forall.mp ok
    refine (flag_le _).trans ?_
    have e : bad v a b c = 1 := flag_true hv
    exact e.ge.trans (single_le_sum (f := fun u => bad u a b c)
      (fun _ _ => flag_nn _) (mem_univ v))
  have cost (v : S) : av p p p (bad v) ≤ 1/(N:ℝ) :=
    (av_map (r := rank v) (marg v)
      (fun a b c => flag (¬(a ≠ b ∧ a ≠ c ∧ b ≠ c)))).trans_le (ties_scalar hN)
  refine (av_mono hp hp hp pt).trans ?_
  have expand : av p p p (fun a b c => ∑ v, bad v a b c) =
      ∑ v, av p p p (bad v) := by simp_rw [av,wgt_sum]
  rw [expand]
  refine (sum_le_sum (fun v _ => cost v)).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul,mul_one_div,div_le_div_iff₀ (Nat.cast_pos.mpr hN) (by norm_num)]
  linarith only [bound]

theorem ties_common (S : Type*) [Fintype S] (hN : 0 < N)
    {t : ℝ} (bound : 4 * (Fintype.card S : ℝ) ≤ (N:ℝ) * t) :
    av (commonLevels N) (commonLevels N) (commonLevels N)
      (fun a b c => flag (¬(∀ _v : S, a ≠ b ∧ a ≠ c ∧ b ≠ c))) ≤ t/4 :=
  ties_per_place (commonLevels_law hN) hN (fun (_ : S) x => x) (fun _ _ => rfl) bound

theorem ties_independent (S : Type*) [Fintype S] (hN : 0 < N)
    {t : ℝ} (bound : 4 * (Fintype.card S : ℝ) ≤ (N:ℝ) * t) :
    av (separateLevels S N) (separateLevels S N) (separateLevels S N)
      (fun a b c => flag (¬(∀ v, a v ≠ b v ∧ a v ≠ c v ∧ b v ≠ c v))) ≤ t/4 :=
  ties_per_place (separateLevels_law S hN) hN (fun v x => x v) (level_coordinate hN) bound

#print axioms mask_common
#print axioms mask_independent
#print axioms level_coordinate
#print axioms ties_per_place
#print axioms ties_common
#print axioms ties_independent
end ConcreteF.TriEnergy.Tree
