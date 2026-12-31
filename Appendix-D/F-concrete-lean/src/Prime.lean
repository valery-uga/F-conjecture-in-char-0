import Mathlib.NumberTheory.LucasLehmer

/-!
# The prime for the explicit characteristic-zero curve

The exponent is fixed. Mathlib's Lucas–Lehmer theorem turns the
primality assertion into a kernel-checkable modular recurrence.
-/
namespace ConcreteF

def primeP : ℕ := 2^1279 - 1

set_option exponentiation.threshold 2048 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem primeP_prime : primeP.Prime := by
  apply lucas_lehmer_sufficiency 1279 (by decide)
  norm_num

set_option exponentiation.threshold 2048 in
theorem primeP_large : 2^816 < primeP := by decide +kernel

#print axioms primeP_prime
#print axioms primeP_large

end ConcreteF
