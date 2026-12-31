import CRTApproxData

/-!
# Explicit finite-place accuracy and simultaneous congruences

The absolute value of the clearing denominator can be arbitrarily small.
The precision at each finite place is therefore chosen after the common
denominator H. The subsequent amplification is congruent to one at every
place tested, so it does not affect this precision.
-/
open scoped Classical NumberField
open NumberField
open RationalSections.Localization (PrimeOf placeNorm)
noncomputable section
namespace ConcreteF.CRT

variable {k V : Type*} [Field k] [NumberField k]

def accuracy (P : PrimeOf k) (H : ℕ) (ε : ℝ) :=
  ⌈(ε * placeNorm (.inr P) (H : k))⁻¹⌉₊ + 1

theorem accuracy_pos (P : PrimeOf k) (H : ℕ) (ε : ℝ) : 0 < accuracy P H ε :=
  Nat.succ_pos _

theorem width_small (P : PrimeOf k) {H : ℕ} (hh : 0 < H) {ε : ℝ} (he : 0 < ε) :
    width P (accuracy P H ε) < ε * placeNorm (.inr P) (H : k) := by
  let d := accuracy P H ε
  let δ := ε * placeNorm (.inr P) (H : k)
  have pd : 0 < δ := mul_pos he ((placeNorm (.inr P)).pos_iff.mpr
    (Nat.cast_ne_zero.mpr hh.ne'))
  have l : δ⁻¹ < (d:ℝ) := by
    have ce := Nat.le_ceil (δ⁻¹)
    change δ⁻¹ < ((⌈δ⁻¹⌉₊ + 1 : ℕ) : ℝ)
    rw [Nat.cast_add, Nat.cast_one]
    exact ce.trans_lt (lt_add_one _)
  have small : d ≤ (Ideal.absNorm P.asIdeal)^d :=
    Nat.lt_two_pow_self.le.trans
      (Nat.pow_le_pow_left (NumberField.HeightOneSpectrum.one_lt_absNorm P) d)
  have k₁ : δ⁻¹ < (Ideal.absNorm P.asIdeal : ℝ)^d := l.trans_le (by exact_mod_cast small)
  have k₂ := (inv_lt_inv₀ ((inv_pos.mpr pd).trans k₁) (inv_pos.mpr pd)).mpr k₁
  rw [inv_inv] at k₂
  exact k₂

theorem amplification_red (P : PrimeOf k) (m n N J E : ℕ)
    (kill : (N : R P m) = 0) :
    red P m (amplification n N J E : 𝓞 k) = 1 := by
  rw [map_natCast]
  simp only [amplification, Nat.cast_add,Nat.cast_one,Nat.cast_mul,kill,
    zero_mul,add_zero]

theorem denominator_norm (P : PrimeOf k) (m n N H J E : ℕ) [NeZero m]
    (kill : (N : R P m) = 0) :
    placeNorm (.inr P) (denominator n N H J E : k) = placeNorm (.inr P) (H:k) := by
  have h := denom_norm P m (a := (amplification n N J E : 𝓞 k))
    (by rw [amplification_red P m n N J E kill]; exact isUnit_one)
  rw [map_natCast] at h
  rw [denominator, Nat.cast_mul, map_mul, h, mul_one]

theorem shift_finite (P : PrimeOf k) {m n N H J E : ℕ} [NeZero m]
    {a y : 𝓞 k} {u : k} (hh : 0 < H)
    (kill : (N : R P m) = 0) (same : red P m a = red P m y)
    (clear : algebraMap (𝓞 k) k y = (H:k)*u) (z : 𝓞 k) (j : ℕ) :
    placeNorm (.inr P) (candidate a z N (denominator n N H J E) j - u) *
      placeNorm (.inr P) (H:k) ≤ width P m := by
  let D := denominator n N H J E
  let B := amplification n N J E
  have ne : (D:k) ≠ 0 := Nat.cast_ne_zero.mpr (denominator_pos hh).ne'
  have congr : red P m (numerator a z N j) = red P m ((B : 𝓞 k) * y) := by
    rw [numerator, map_add, map_mul, map_natCast, kill, zero_mul, add_zero,
      map_mul, amplification_red P m n N J E kill, one_mul, same]
  have h := (norm_le_iff_red P m (numerator a z N j) ((B : 𝓞 k) * y)).mpr congr
  have eq : algebraMap (𝓞 k) k (numerator a z N j) - algebraMap (𝓞 k) k ((B : 𝓞 k) * y) =
      (candidate a z N D j - u) * (D:k) := by
    rw [candidate, sub_mul,div_mul_cancel₀ _ ne,map_mul, map_natCast, clear]
    change _ - (B:k) * ((H:k)*u) = _ - u * ((H*B:ℕ):k)
    rw [Nat.cast_mul]
    ring
  rw [eq, map_mul, denominator_norm P m n N H J E kill] at h
  exact h

section
variable [Fintype V]
variable {w : k} {n : ℕ} [NeZero n] [IsCyclotomicExtension {n} ℚ k]

/-- The initial CRT representative simultaneously controls its finite residues,
all complex absolute values, and its expression depth. -/
theorem initial_lift (hw : IsPrimitiveRoot w n)
    (π : V → PrimeOf k) (m : V → ℕ) (inj : Function.Injective π)
    (y : V → 𝓞 k) :
    ∃ a : 𝓞 k,
      RatFunc.C (algebraMap (𝓞 k) k a) ∈ opSet w (liftDepth n (modulus π m)) ∧
      (∀ v : InfinitePlace k,
       ‖v.embedding (algebraMap (𝓞 k) k a)‖ ≤ (n:ℝ) * modulus π m) ∧
      ∀ v, red (π v) (m v) a = red (π v) (m v) (y v) := by
  obtain ⟨x,hx⟩ := reduction_surjective π m inj (fun v => red (π v) (m v) (y v))
  refine ⟨reduceCoeffs hw (modulus π m) x, reduceCoeffs_small hw _ (modulus_pos π m) x,
    reduceCoeffs_arch hw _ (modulus_pos π m) x, fun v => ?_⟩
  rw [reduceCoeffs_mod hw _ (modulus_pos π m) (modulus_zero_at π m v)]
  exact congrFun hx v

end
#print axioms width_small
#print axioms shift_finite
#print axioms initial_lift
end ConcreteF.CRT
