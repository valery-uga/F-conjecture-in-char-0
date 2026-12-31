import CRT
import LocalHesseLift

/-!
# Congruences in an ideal-power quotient and the corresponding absolute value

A denominator with unit image has absolute value one. A fraction with a
unit denominator is integral at this place, and two fractions with equal
reductions differ by at most the inverse mth power of the residue size.
-/
open scoped NumberField Classical NNReal
open NumberField RationalSections
open RationalSections.Localization (PrimeOf placeNorm)
open ConcreteF.Final
noncomputable section
namespace ConcreteF.CRT

variable {k : Type*} [Field k] [NumberField k]

def width (P : PrimeOf k) (m : ℕ) : ℝ := ((Ideal.absNorm P.asIdeal : ℝ)^m)⁻¹

theorem width_pos (P : PrimeOf k) (m : ℕ) : 0 < width P m := by
  have h : 0 < Ideal.absNorm P.asIdeal :=
    lt_trans Nat.zero_lt_one (NumberField.HeightOneSpectrum.one_lt_absNorm P)
  unfold width
  positivity

theorem width_le_one (P : PrimeOf k) (m : ℕ) : width P m ≤ 1 := by
  have h := (NumberField.HeightOneSpectrum.one_lt_absNorm P).le
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast h))

theorem width_card (P : PrimeOf k) (m : ℕ) :
    width P m = ((Fintype.card (res P) : ℝ)^m)⁻¹ := by
  rw [← Nat.card_eq_fintype_card, width, Ideal.absNorm_apply]
  rfl

theorem norm_integer (P : PrimeOf k) (a : 𝓞 k) :
    placeNorm (.inr P) (algebraMap (𝓞 k) k a) ≤ 1 := by
  rw [← Localization.norm_placeMap]
  exact FinitePlace.norm_le_one k P a

theorem norm_one_iff (P : PrimeOf k) (a : 𝓞 k) :
    placeNorm (.inr P) (algebraMap (𝓞 k) k a) = 1 ↔ a ∉ P.asIdeal := by
  rw [← Localization.norm_placeMap]
  exact FinitePlace.norm_eq_one_iff_notMem k P a

theorem norm_le_iff_mem (P : PrimeOf k) (m : ℕ) (a : 𝓞 k) :
    placeNorm (.inr P) (algebraMap (𝓞 k) k a) ≤ width P m ↔ a ∈ P.asIdeal ^ m := by
  rw [← Localization.norm_placeMap]
  change ‖(FinitePlace.embedding P) ((algebraMap (𝓞 k) k) a)‖ ≤ _ ↔ _
  rw [FinitePlace.norm_embedding_int, ← P.intValuation_le_pow_iff_mem]
  have mono := WithZeroMulInt.toNNReal_strictMono (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal P)
  rw [← mono.le_iff_le (a := P.intValuation a), ← NNReal.coe_le_coe]
  have ne : (WithZero.exp (-(m:ℤ))) ≠ 0 := by simp
  rw [WithZeroMulInt.toNNReal_neg_apply _ ne]
  change _ ≤ _ ↔ (_ : ℝ) ≤ (((Ideal.absNorm P.asIdeal : ℝ≥0) ^ (-(m:ℤ)) : ℝ≥0) : ℝ)
  rw [NNReal.coe_zpow, zpow_neg, zpow_natCast, NNReal.coe_natCast, width]

theorem norm_le_iff_red (P : PrimeOf k) (m : ℕ) (a b : 𝓞 k) :
    placeNorm (.inr P) (algebraMap (𝓞 k) k a - algebraMap (𝓞 k) k b) ≤ width P m ↔
    red P m a = red P m b := by
  rw [← map_sub, norm_le_iff_mem]
  exact Ideal.Quotient.eq.symm

theorem denom_norm (P : PrimeOf k) (m : ℕ) [NeZero m] {a : 𝓞 k}
    (h : IsUnit (red P m a)) : placeNorm (.inr P) (algebraMap (𝓞 k) k a) = 1 := by
  rw [norm_one_iff, ← Ideal.Quotient.eq_zero_iff_mem]
  exact projection_red P m a ▸ (projection_unit P m _).mp h

variable {P : PrimeOf k} {m : ℕ} [NeZero m]
    {L : QuotientLift (𝓞 k) k (R P m)}

theorem reduces_bounded (he : L.emb = algebraMap (𝓞 k) k)
    (hr : L.red = red P m) {x : k} {r : R P m} (hx : L.Reduces x r) :
    placeNorm (.inr P) x ≤ 1 := by
  obtain ⟨a,b,hb,eq,_⟩ := hx
  rw [he] at eq
  rw [hr] at hb
  have h := norm_integer P a
  rw [← eq, map_mul, denom_norm P m hb, one_mul] at h
  exact h

theorem reduces_small (he : L.emb = algebraMap (𝓞 k) k)
    (hr : L.red = red P m) {x : k} (hx : L.Reduces x 0) :
    placeNorm (.inr P) x ≤ width P m := by
  obtain ⟨a,b,hb,eq,zero⟩ := hx
  rw [he] at eq
  rw [hr] at hb
  rw [mul_zero,hr] at zero
  have h := (norm_le_iff_mem P m a).mpr (Ideal.Quotient.eq_zero_iff_mem.mp zero.symm)
  rw [← eq, map_mul, denom_norm P m hb, one_mul] at h
  exact h

theorem reduces_close (he : L.emb = algebraMap (𝓞 k) k)
    (hr : L.red = red P m) {x y : k} {r : R P m}
    (hx : L.Reduces x r) (hy : L.Reduces y r) :
    placeNorm (.inr P) (x-y) ≤ width P m :=
  reduces_small he hr (by simpa only [sub_self] using hx.sub hy)

#print axioms norm_le_iff_mem
#print axioms reduces_bounded
#print axioms reduces_close
end ConcreteF.CRT
