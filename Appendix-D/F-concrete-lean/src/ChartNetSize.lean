import CRTScalar

/-!
# Scalar sizes fit in one elementary growth step

For this comparison it is enough that the work parameter already
dominates the prime fixed in the theorem.
-/

namespace ConcreteF.SecondChart
open Budget

theorem scalarBound_le_P {d : ℕ} (ht : primeP ≤ d) :
    CRT.scalarBound d ≤ ExplicitCurve.P d := by
  have hd : 100 ≤ d :=
    (show 100 ≤ 2^816 by decide +kernel).trans (primeP_large.le.trans ht)
  have hD : dimD ≤ T d d := by
    have h : dimD ≤ d^4+3*d := by unfold dimD; omega
    exact h.trans (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le)
  have ht' := T_ge hd d
  have m : CRT.coefficientBound d ≤ T d d ^ 5 := by
    unfold CRT.coefficientBound
    apply (Nat.mul_le_mul_right _ hD).trans
    rw [←sq]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  apply le_trans _ (product_le_P hd)
  unfold CRT.scalarBound
  exact (Nat.pow_le_pow_left m _).trans
    (Nat.pow_le_pow_right (pow_pos (show 0 < T d d by omega) _) hD)

#print axioms scalarBound_le_P
end ConcreteF.SecondChart
