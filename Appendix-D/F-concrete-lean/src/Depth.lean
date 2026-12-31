import MarksBudgetDepth

/-!
The number of arithmetic levels paid for the action is still explicit.
We set two levels aside to allow the whole bounded transformation family
to act before clearing denominators, rather than just a prescribed list.
-/
namespace ConcreteF
open ExplicitCurve

private opaque lockNat (n : Nat) : {m // m = n} := ⟨n,rfl⟩

def budgetAt (i a : Nat) := (lockNat (H i identity (2^a))).val

theorem budgetAt_eq (i a : Nat) :
    budgetAt i a = H i identity (2^a) := (lockNat _).property

theorem budgetAt_le {i j a : Nat} (h : i ≤ j) : budgetAt i a ≤ budgetAt j a := by
  rw [budgetAt_eq, budgetAt_eq]
  exact levels_mono h _ _

theorem growOne (i x : Nat) : E (H i identity x) ≤ H (i+1) identity x := by
  have h : E (H i identity x) ≤ H i identity (H i identity x) := Budget.E_le_level _ _
  have h2 := repeat_size (H i identity) (H i identity) (srefl _)
    (two_le_count x) (Nat.le_refl x)
  have h3 := (H i).pays (H i identity) x
  have h4 := repeat_level (H i) (srefl identity) (two_le_count x) x
  exact Nat.le_trans h (Nat.le_trans h2 (Nat.le_trans h3 h4))

theorem growBudget (i a : Nat) : E (budgetAt i a) ≤ budgetAt (i+1) a := by
  rw [budgetAt_eq,budgetAt_eq]
  exact growOne i _

theorem budgetTwo (i a : Nat) : P (E (budgetAt i a)) ≤ budgetAt (i+2) a :=
  Nat.le_trans (Budget.ground_le_E _)
    (Nat.le_trans (E.mono (growBudget i a)) (growBudget (i+1) a))

theorem budgetAt_pos (i a : Nat) : 2^a ≤ budgetAt i a := by
  rw [budgetAt_eq]
  exact (H _ _).grows _

theorem cost_inside {i : Nat} (h : 378 ≤ i) (a : Nat) : scheduleAt a ≤ budgetAt i a := by
  rw [budgetAt_eq]
  exact raiseLevel (Schedule.marks_cost directBlock directBlockPays)
    h identity id (fun _ => Nat.le_refl _) _

set_option exponentiation.threshold 5000

def depth (i : Nat) := budgetAt i (2^4096)
def actionDepth : Nat := budgetAt 999997 (2^4096)

theorem depth_eq (i : Nat) :
    depth i = H i identity (2^(2^4096)) := budgetAt_eq i (2^4096)

theorem actionDepth_eq :
    actionDepth = H 999997 identity (2^(2^4096)) := depth_eq 999997

private theorem budget_cover (a t : Nat) (h : t = H 999999 identity (2^a)) :
    P (E (budgetAt 999997 a)) ≤ t := by
  rw [h,← budgetAt_eq]
  exact budgetTwo 999997 a

private theorem budget_cover2 (a : Nat) (t : Nat) (h : t = H 999999 identity (2^a)) :
    P (E (budgetAt 999997 a)) ≤ t := budget_cover a t h

theorem action_cost : P (E actionDepth) ≤ fixedDepth :=
  budget_cover2 (2^4096) fixedDepth fixedDepth_eq

theorem action_schedule : scheduleAt (2^4096) ≤ actionDepth :=
  cost_inside (show 378 ≤ 999997 by decide) (2^4096)

private theorem tiny (a : Nat) : a ≤ budgetAt 999997 a :=
  Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (budgetAt_pos 999997 a)

theorem action_large : 2^4096 ≤ actionDepth :=
  tiny (2^4096)

theorem depth_le_action {i : Nat} (h : i ≤ 999997) : depth i ≤ actionDepth :=
  budgetAt_le h

theorem depth_growth (i : Nat) : E (depth i) ≤ depth (i+1) :=
  growBudget i (2^4096)

#print axioms actionDepth_eq
#print axioms action_cost
#print axioms action_schedule
#print axioms action_large
end ConcreteF
