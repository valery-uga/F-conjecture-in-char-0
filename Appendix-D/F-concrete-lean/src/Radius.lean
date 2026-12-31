import Schedule

/-!
The integer in equation (1.2). We keep the value packaged with an equality
to its defining expression. This prevents an attempted evaluation of
2^(2^4096) during definitional equality testing. Both the value and the
equality are provided to the kernel by the constructor below.
-/
namespace ConcreteF
open ExplicitCurve

private opaque keep (n : Nat) : {m // m = n} := ⟨n,rfl⟩

private def atExponent (a : Nat) := (keep (H (10^6) identity (2^a))).val

private theorem atExponent_eq (a : Nat) :
    atExponent a = H (10^6) identity (2^a) := (keep _).property

private theorem atExponent_pos (a : Nat) : 1 ≤ atExponent a := by
  rw [atExponent_eq]
  exact Nat.le_trans (Nat.one_le_pow _ 2 (by decide)) ((H _ _).grows _)

private theorem atExponent_schedule (a : Nat) :
    (Schedule.taskMarks ⟨directBlock, directBlockPays⟩).cost id (2^a) ≤ atExponent a := by
  rw [atExponent_eq]
  exact Schedule.mark_bound directBlock directBlockPays _

def radius : Nat := atExponent (2^4096)

theorem size_at_least_one : 1 ≤ radius := atExponent_pos _

set_option exponentiation.threshold 5000 in
theorem radius_exact : radius = H (10^6) identity (2^(2^4096)) := atExponent_eq (2^4096)

def scheduleAt (a : Nat) :=
  (Schedule.taskMarks ⟨directBlock, directBlockPays⟩).cost id (2^a)
private theorem scheduleAt_le (a : Nat) : scheduleAt a ≤ atExponent a :=
  atExponent_schedule a

set_option exponentiation.threshold 5000 in
theorem schedule_bound : scheduleAt (2^4096) ≤ radius :=
  scheduleAt_le (2^4096)

#print axioms radius_exact
#print axioms size_at_least_one
#print axioms schedule_bound
end ConcreteF
