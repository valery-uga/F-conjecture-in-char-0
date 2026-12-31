import CRTScalar
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients

/-!
# Controlling exceptional places and products of residue characteristics

A prime of norm at most Q contains Q!. Distinct such primes are comaximal.
The norm of their product is at most (Q!)^[k:ℚ]. The same estimate bounds
the cardinality of the set and controls the modulus used for weak approximation.
-/
open scoped Classical NumberField
open NumberField IsDedekindDomain RationalSections
open RationalSections.Localization (PrimeOf placeNorm)
noncomputable section
namespace ConcreteF.CRT

variable {k V : Type*} [Field k] [NumberField k] [Fintype V]

theorem factorial_mem (P : PrimeOf k) {Q : ℕ}
    (h : Ideal.absNorm P.asIdeal ≤ Q) : (Q.factorial : 𝓞 k) ∈ P.asIdeal := by
  have p : 0 < Ideal.absNorm P.asIdeal :=
    lt_trans Nat.zero_lt_one (NumberField.HeightOneSpectrum.one_lt_absNorm P)
  exact P.asIdeal.mem_of_dvd (Nat.cast_dvd_cast (Nat.dvd_factorial p h)) (Ideal.absNorm_mem _)

theorem norm_product_le (π : V → PrimeOf k) (inj : Function.Injective π)
    {Q : ℕ} (cap : ∀ v, Ideal.absNorm (π v).asIdeal ≤ Q) :
    (∏ v, Ideal.absNorm (π v).asIdeal) ≤ Q.factorial ^ Module.finrank ℚ k := by
  have cop : (↑(Finset.univ : Finset V) : Set V).Pairwise
      (Function.onFun IsCoprime (fun v => (π v).asIdeal)) := by
    intro i _ j _ ne
    exact Ideal.isCoprime_of_isMaximal
      (fun e => ne (inj (HeightOneSpectrum.asIdeal_injective e)))
  have sub : Ideal.span ({(Q.factorial : 𝓞 k)} : Set (𝓞 k)) ≤
      ∏ v, (π v).asIdeal := by
    rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime cop]
    refine le_iInf fun v => le_iInf fun _ => ?_
    exact (Ideal.span_singleton_le_iff_mem _).mpr (factorial_mem _ (cap v))
  have dv := Ideal.absNorm_dvd_absNorm_of_le sub
  rw [map_prod, Ideal.absNorm_span_natCast, RingOfIntegers.rank] at dv
  exact Nat.le_of_dvd (pow_pos (Nat.factorial_pos _) _) dv

theorem prime_count (π : V → PrimeOf k) (inj : Function.Injective π)
    {Q : ℕ} (cap : ∀ v, Ideal.absNorm (π v).asIdeal ≤ Q) :
    Fintype.card V ≤ Q.factorial ^ Module.finrank ℚ k := by
  refine le_trans Nat.lt_two_pow_self.le (le_trans ?_ (norm_product_le π inj cap))
  rw [← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod' fun v _ => NumberField.HeightOneSpectrum.one_lt_absNorm (π v)

theorem modulus_power_le (π : V → PrimeOf k) (inj : Function.Injective π)
    {Q : ℕ} (cap : ∀ v, Ideal.absNorm (π v).asIdeal ≤ Q) (m : ℕ) :
    modulus π (fun _ => m) ≤ (Q.factorial ^ Module.finrank ℚ k) ^ m := by
  have h : (∏ v, charAt (π v)) ≤ ∏ v, Ideal.absNorm (π v).asIdeal := by
    refine Finset.prod_le_prod' (fun v _ => (charAt_le_card (π v)).trans ?_)
    rw [← Nat.card_eq_fintype_card,Ideal.absNorm_apply]
    exact le_rfl
  rw [modulus,Finset.prod_pow]
  exact Nat.pow_le_pow_left (h.trans (norm_product_le π inj cap)) _

theorem arch_count (σ : V → InfinitePlace k) (inj : Function.Injective σ) :
    Fintype.card V ≤ Module.finrank ℚ k :=
  (Fintype.card_le_of_injective (fun v => (σ v).embedding)
    ((InfinitePlace.embedding_injective k).comp inj)).trans_eq (Embeddings.card k ℂ)

def primeList (k : Type*) [Field k] [NumberField k] (Q : ℕ) : Finset (PrimeOf k) :=
  (Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le (R := 𝓞 k) Q).toFinset

theorem mem_primeList {Q : ℕ} {P : PrimeOf k} :
    P ∈ primeList k Q ↔ Ideal.absNorm P.asIdeal ≤ Q :=
  Set.Finite.mem_toFinset _

theorem primeList_card (k : Type*) [Field k] [NumberField k] (Q : ℕ) :
    (primeList k Q).card ≤ Q.factorial ^ Module.finrank ℚ k := by
  rw [← Fintype.card_coe]
  exact prime_count Subtype.val Subtype.val_injective (fun v => mem_primeList.mp v.property)

theorem support_inside {x : Ground} {t : ℕ} (ht : primeP ≤ t)
    (hx : RatFunc.C x ∈ opSet omegaK t) (nz : x ≠ 0) {P : PrimeOf Ground}
    (bad : placeNorm (.inr P) x ≠ 1) :
    P ∈ primeList Ground (scalarBound t) :=
  mem_primeList.mpr (ground_support ht hx nz bad)

#print axioms prime_count
#print axioms modulus_power_le
#print axioms primeList_card
#print axioms support_inside
end ConcreteF.CRT
