import Radius

/-! The exact depth allowance and its budget in the integer from (1.2). -/
open ExplicitCurve
namespace ConcreteF

namespace Budget

theorem ground_le_E (x : Nat) : P x ≤ E x := by
  have h : 1 ≤ x^x := by
    cases x with
    | zero => decide
    | succ n => exact Nat.pow_pos (Nat.succ_pos _)
  exact repeat_size P P (srefl _) h (Nat.le_refl x)

theorem E_le_level (i x : Nat) : E x ≤ H i identity x := by
  have h : E x ≤ sandwich identity x := E.grows (E x)
  have g : sandwich identity x ≤ H 0 identity x :=
    repeat_size (sandwich identity) (sandwich identity) (srefl _)
      (show 1 ≤ count x from Nat.le_trans (show 1 ≤ 2 by decide) (two_le_count x)) (Nat.le_refl x)
  exact Nat.le_trans (Nat.le_trans h g) (levels_mono (Nat.zero_le i) identity x)

theorem level_next (i x : Nat) : P (H i identity x) ≤ H (i+1) identity x := by
  have h : P (H i identity x) ≤ H i identity (H i identity x) :=
    Nat.le_trans (ground_le_E _) (E_le_level i _)
  have h2 := repeat_size (H i identity) (H i identity) (srefl _)
    (two_le_count x) (Nat.le_refl x)
  have h3 := (H i).pays (H i identity) x
  have h4 := repeat_level (H i) (srefl identity) (two_le_count x) x
  exact Nat.le_trans h (Nat.le_trans h2 (Nat.le_trans h3 h4))

theorem P_of_prescribed {z r x : Nat} (hz : z = H 999999 identity x)
    (hr : r = H (10^6) identity x) : P z ≤ r := by
  rw [hz,hr]
  exact level_next 999999 x

end Budget

private opaque protectDepth (n : Nat) : {k // k = n} := ⟨n,rfl⟩

private def depthAt (a : Nat) : Nat :=
  (protectDepth (H 999999 identity (2^a))).val

private theorem depthAt_eq (a : Nat) : depthAt a = H 999999 identity (2^a) :=
  (protectDepth _).property

set_option exponentiation.threshold 5000

private theorem depthAt_lower (a : Nat) (h : 1279 ≤ a) :
    2^1279 - 1 ≤ depthAt a := by
  rw [depthAt_eq]
  exact Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) h)
    ((H 999999 identity).grows (2^a)))

private theorem schedule_le_depthAt (a : Nat) : scheduleAt a ≤ depthAt a := by
  rw [depthAt_eq]
  exact raiseLevel (Schedule.marks_cost directBlock directBlockPays)
    (show 378 ≤ 999999 by decide) identity id (fun _ => Nat.le_refl _) (2^a)

def fixedDepth : Nat := depthAt (2^4096)

set_option exponentiation.threshold 5000 in
theorem fixedDepth_eq : fixedDepth = H 999999 identity (2^(2^4096)) :=
  depthAt_eq (2^4096)

set_option exponentiation.threshold 5000 in
theorem fixedDepth_large_int : 2^1279 - 1 ≤ fixedDepth :=
  depthAt_lower (2^4096) (by decide +kernel)

set_option exponentiation.threshold 5000 in
theorem fixedDepth_schedule : scheduleAt (2^4096) ≤ fixedDepth :=
  schedule_le_depthAt (2^4096)

private theorem depthAt_P_bound (a r : Nat) (hr : r = H (10^6) identity (2^a)) :
    P (depthAt a) ≤ r :=
  Budget.P_of_prescribed (x := 2^a) (depthAt_eq a) hr

theorem fixedDepth_P_le_radius : P fixedDepth ≤ radius :=
  depthAt_P_bound (2^4096) radius radius_exact


#print axioms fixedDepth_P_le_radius
end ConcreteF
