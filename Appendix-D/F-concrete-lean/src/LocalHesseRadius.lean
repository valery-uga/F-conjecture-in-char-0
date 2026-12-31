import Radius

/-! The largest coefficient among the nine labels has absolute value 12. -/

namespace ConcreteF.Nine

private theorem small_pow (n : Nat) (hn : 4 ≤ n) (v : Nat)
    (e : v = ExplicitCurve.H (10^6) ExplicitCurve.identity (2^n)) : 12 ≤ v := by
  rw [e]
  exact Nat.le_trans (show 12 ≤ 2^4 by decide)
    (Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
      ((ExplicitCurve.H (10^6) ExplicitCurve.identity).grows (2^n)))

set_option exponentiation.threshold 5000 in
theorem radius_ge_12 : 12 ≤ radius := small_pow (2^4096) (by decide +kernel) radius radius_exact

#print axioms radius_ge_12
end ConcreteF.Nine
