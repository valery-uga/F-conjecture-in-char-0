import FROddDefs
import FRAvg

/-!
# Comparing nine global observations with the local ones

The local mass at a place is arbitrary and the reading may change
with that place. Each of the nine disagreement bounds is already
summed over the places. No error is multiplied by the size of a ring,
the number of places or the number of placements.
-/
open scoped Classical BigOperators
open RationalSections RationalSections.Rooted RationalSections.Localization
noncomputable section
namespace ConcreteF.Final

variable {k I A V : Type*} [Field k] [Fintype I] [Fintype V]
    {R : V → Type*}

theorem odd_single_transfer (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (Y Z : I → Hesse → Fin 4)
    (rule : ∀ i, 0 < w i → HesseLineRule (Y i)) :
    mass w (fun i => Blocks.parity (Y i)) ≤
      mass w (fun i => HesseLineRule (Z i) ∧ Blocks.parity (Z i)) +
        ∑ j : Hesse, mass w (fun i => Y i j ≠ Z i j) := by
  unfold mass
  rw [Finset.sum_comm (f := fun j i => w i * flag (Y i j ≠ Z i j)), ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.mul_sum, ← mul_add]
  rcases (hw i).eq_or_lt with hz|hp
  · rw [← hz,zero_mul,zero_mul]
  apply mul_le_mul_of_nonneg_left _ (hw i)
  dsimp only
  by_cases eq : Y i = Z i
  · rw [← eq, and_iff_right (rule i hp)]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => flag_nn _)
  obtain ⟨j,hj⟩ := Function.ne_iff.mp eq
  have lower := Finset.single_le_sum (f := fun l => flag (Y i l ≠ Z i l))
    (fun _ _ => flag_nn _) (Finset.mem_univ j)
  rw [flag_true hj] at lower
  exact (flag_le _).trans (lower.trans (le_add_of_nonneg_left (flag_nn _)))

/-- The precise comparison needed before averaging over all placements. -/
theorem odd_transfer (wt : V → I → ℝ) (hw : ∀ v i, 0 ≤ wt v i)
    (χ : I → RatFunc k → Fin 4) (H : A → Hesse → RatFunc k)
    (X : ∀ v, A → Hesse → Pt (R v)) (χs : ∀ v, I → Coloring (R v))
    (rule : ∀ a v i, 0 < wt v i → HesseLineRule (χ i ∘ H a))
    {ε : ℝ}
    (move : ∀ a j, (∑ v, mass (wt v) (fun i => χ i (H a j) ≠ χs v i (X v a j))) ≤ ε)
    (a : A) :
    (∑ v, mass (wt v) (fun i => Blocks.parity (χ i ∘ H a))) ≤
      (∑ v, mass (wt v) (fun i => oddGood (χs v i) (X v a))) + 9*ε := by
  have each (v : V) := odd_single_transfer (wt v) (hw v)
    (fun i => χ i ∘ H a) (fun i => χs v i ∘ X v a) (rule a v)
  refine (Finset.sum_le_sum fun v _ => each v).trans ?_
  rw [Finset.sum_add_distrib]
  apply add_le_add le_rfl
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun j _ => move a j).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,show Fintype.card Hesse = 9 by decide]
  norm_num

#print axioms odd_transfer
end ConcreteF.Final
