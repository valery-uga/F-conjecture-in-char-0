import CRTQuotient

/-!
# Simultaneous reduction and a common integer modulus

A finite family of distinct primes gives a surjection to the product
of their power quotients. The product of the residue characteristics
raised to the respective depths kills that product ring, even when the
underlying rational primes repeat.
-/
open scoped NumberField Classical
open NumberField IsDedekindDomain
open RationalSections.Localization (PrimeOf)
noncomputable section
namespace ConcreteF.CRT

variable {k V : Type*} [Field k] [NumberField k]

def charAt (P : PrimeOf k) : ℕ := ringChar (res P)

theorem charAt_prime (P : PrimeOf k) : (charAt P).Prime :=
  CharP.char_is_prime (res P) (ringChar (res P))

theorem charAt_pos (P : PrimeOf k) : 0 < charAt P := (charAt_prime P).pos

theorem charAt_dvd_card (P : PrimeOf k) : charAt P ∣ Fintype.card (res P) :=
  (ringChar.spec (res P) _).mp (Nat.cast_card_eq_zero (res P))

theorem charAt_le_card (P : PrimeOf k) : charAt P ≤ Fintype.card (res P) :=
  Nat.le_of_dvd Fintype.card_pos (charAt_dvd_card P)

theorem charAt_mem (P : PrimeOf k) : (charAt P : 𝓞 k) ∈ P.asIdeal := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
  exact CharP.cast_eq_zero (res P) (ringChar (res P))

theorem pow_charAt_zero (P : PrimeOf k) (m : ℕ) :
    ((charAt P ^ m : ℕ) : R P m) = 0 := by
  rw [← map_natCast (red P m), Nat.cast_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow (charAt_mem P) m)

variable (π : V → PrimeOf k) (m : V → ℕ)

/-- Componentwise map from the ring of integers, with no choice of lifts. -/
def reduction : 𝓞 k →+* ((v : V) → R (π v) (m v)) :=
  RingHom.pi fun v => red (π v) (m v)

@[simp] theorem reduction_apply (x : 𝓞 k) (v : V) :
    reduction π m x v = red (π v) (m v) x := rfl

theorem comaximal (inj : Function.Injective π) {v u : V} (h : v ≠ u) :
    IsCoprime ((π v).asIdeal ^ m v) ((π u).asIdeal ^ m u) := by
  apply IsCoprime.pow
  apply Ideal.isCoprime_iff_sup_eq.mpr
  exact (π v).isMaximal.coprime_of_ne (π u).isMaximal
    (fun e => h <| inj <| HeightOneSpectrum.asIdeal_injective e)

theorem reduction_surjective [Finite V] (inj : Function.Injective π) :
    Function.Surjective (reduction π m) := by
  intro x
  obtain ⟨a,ha⟩ := Ideal.pi_quotient_surjective
    (I := fun v => (π v).asIdeal ^ m v) (fun _ _ h => comaximal π m inj h) x
  exact ⟨a,funext ha⟩

variable [Fintype V]

def modulus : ℕ := ∏ v, charAt (π v) ^ m v

theorem modulus_pos : 0 < modulus π m :=
  Finset.prod_pos fun v _ => pow_pos (charAt_pos (π v)) (m v)

theorem modulus_bound :
    modulus π m ≤ ∏ v, Fintype.card (res (π v)) ^ m v :=
  Finset.prod_le_prod' (fun v _ => Nat.pow_le_pow_left (charAt_le_card (π v)) (m v))

theorem modulus_zero_at (v : V) :
    (modulus π m : R (π v) (m v)) = 0 := by
  have hd : charAt (π v) ^ m v ∣ modulus π m :=
    Finset.dvd_prod_of_mem (fun u => charAt (π u) ^ m u) (Finset.mem_univ v)
  obtain ⟨n, hn⟩ := hd
  rw [hn, Nat.cast_mul, pow_charAt_zero, zero_mul]

theorem modulus_zero :
    (modulus π m : ((v : V) → R (π v) (m v))) = 0 := by
  funext v
  simp only [Pi.natCast_apply, Pi.zero_apply, modulus_zero_at]

#print axioms reduction_surjective
#print axioms modulus_zero
end ConcreteF.CRT
