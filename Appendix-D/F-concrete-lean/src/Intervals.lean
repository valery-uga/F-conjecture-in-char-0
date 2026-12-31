import Depth
/-!
# Finite intervals for the two telescoping arguments

When the table is already fixed at actionDepth, we can enlarge a list by
replacing it with a whole arithmetic closure at the next cut. This avoids
choosing its elements one at a time. All the intervening cuts leave space
for a further calculation.
-/
open ExplicitCurve
namespace ConcreteF.Windows

private opaque lockSize (s : Size) : {b // b = s} := ⟨s,rfl⟩

def jump (i : Nat) : Size := (lockSize (H i identity)).val

theorem jump_eq (i : Nat) : jump i = H i identity := (lockSize _).property

theorem jump_order {a b : Nat} (h : a ≤ b) : jump a ≤ jump b := by
  rw [jump_eq, jump_eq]
  exact levels_mono h _

theorem jump_le {a b x y : Nat} (h : a ≤ b) (g : x ≤ y) :
    jump a x ≤ jump b y := Nat.le_trans (jump_order h _) ((jump b).mono g)

theorem E_le_jump (i x : Nat) : E x ≤ jump i x := by
  rw [jump_eq]
  exact Budget.E_le_level _ _

theorem P_le_jump (i x : Nat) : P x ≤ jump i x :=
  Nat.le_trans (Budget.ground_le_E _) (E_le_jump i x)

theorem jump_budget (i x : Nat) {m : Nat} (h : m ≤ count x) :
    repeatFn (jump i).eval m x ≤ jump (i+1) x := by
  rw [jump_eq,jump_eq]
  have hi := repeat_size (H i identity) (H i identity) (srefl _)
      h (Nat.le_refl x)
  have step := (H i).pays (H i identity) x
  have bigger := repeat_level (H i) (srefl identity) (two_le_count x) x
  exact Nat.le_trans hi (Nat.le_trans step bigger)

theorem jump_twice (i x : Nat) :
    jump i (jump i x) ≤ jump (i+1) x := jump_budget i x (two_le_count _)

theorem jump_comp {a b c x : Nat} (ha : a < c) (hb : b < c) :
    jump a (jump b x) ≤ jump c x := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt ha))
  exact Nat.le_trans (jump_le (Nat.le_of_lt_succ ha) (jump_order (Nat.le_of_lt_succ hb) x))
    (jump_twice i x)

private theorem samePower {a b c n : Nat} (ha : a < c) (hb : b < c) :
    jump a (budgetAt b n) ≤ budgetAt c n := by
  rw [budgetAt_eq,budgetAt_eq,← jump_eq b,← jump_eq c]
  exact jump_comp ha hb

theorem jump_depth {a b c : Nat} (ha : a < c) (hb : b < c) :
    jump a (depth b) ≤ depth c := samePower ha hb

def start := depth 0
def out (x : Nat) := jump 800000 x
def first (x : Nat) := jump 100000 x
def base (x : Nat) := first (first x)
def horizon (u : Nat) := jump 400000 u
def inside (z : Nat) := jump 300000 z
def middle (z : Nat) := jump 10000 z
def late (z : Nat) := jump 70000 z

def run (i x m : Nat) := repeatFn (jump i).eval m x
theorem run_step (i x m : Nat) :
    run i x (m+1) = jump i (run i x m) := rfl

theorem run_grows (i x m : Nat) : x ≤ run i x m := repeat_size_grows (jump i) x m

theorem run_mono (i x m : Nat) : run i x m ≤ run i x (m+1) :=
  (jump i).grows _

set_option exponentiation.threshold 5000 in
theorem start_large : 2^4096 ≤ start :=
  let tiny : ∀ n : Nat, n ≤ budgetAt 0 n :=
    fun n => Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (budgetAt_pos 0 n)
  tiny (2^4096)

theorem out_end {m : Nat} (h : m ≤ 2^30) : run 800000 start m ≤ depth 800002 :=
  Nat.le_trans (jump_budget 800000 start
    (Nat.le_trans h (Nat.le_trans (Nat.pow_le_pow_right (by decide)
      (by decide : 30 ≤ 4096)) (Nat.le_trans start_large
        (Nat.le_trans (Nat.le_succ _) (count_ge _))))))
    (jump_depth (by decide : 800001 < 800002) (by decide : 0 < 800002))

theorem out_next {x : Nat} (h : x ≤ depth 800002) : out x ≤ depth 800003 :=
  Nat.le_trans ((jump 800000).mono h) (jump_depth (by decide) (by decide))

theorem base_le (x : Nat) : base x ≤ jump 100001 x := jump_twice 100000 _

theorem inside_end {x m : Nat} (h : m ≤ count (base x)) :
    run 300000 (base x) m ≤ horizon x :=
  Nat.le_trans (jump_budget _ _ h)
    (Nat.le_trans ((jump 300001).mono (base_le x))
      (jump_comp (by decide : 300001 < 400000) (by decide)))

theorem inside_room {x z : Nat} (h : inside z ≤ out x) (b : x ≤ depth 800002) :
    inside z ≤ depth 999993 := Nat.le_trans h (Nat.le_trans (out_next b)
      (budgetAt_le (by decide : 800003 ≤ 999993)))

theorem middle_le (z : Nat) : middle z ≤ late z :=
  jump_order (by decide : 10000 ≤ 70000) z

theorem late_smaller (z : Nat) : E (late z) ≤ inside z :=
  Nat.le_trans (E_le_jump 0 _) (jump_comp (by decide : 0 < 300000) (by decide : 70000 < 300000))

theorem middle_space (z : Nat) : P (P (middle z)) ≤ late z :=
  Nat.le_trans (P_le_jump 0 _)
    (Nat.le_trans ((jump 0).mono (Nat.le_trans (P_le_jump 0 _)
      (jump_comp (by decide : 0 < 10001) (by decide : 10000 < 10001))))
      (jump_comp (by decide : 0 < 70000) (by decide : 10001 < 70000)))

#print axioms out_end
#print axioms inside_end
#print axioms inside_room
end ConcreteF.Windows
