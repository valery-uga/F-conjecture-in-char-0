import CRTHeight
import MarksBudgetFixed

/-!
# Uniform bounds for archimedean values, denominators and prime support

Every constant field label of depth ≤ t is a quotient a/b of algebraic
integers bounded at all conjugates by D T(t,t). A single integer depending
only on t and the field clears all such denominators, and every prime which
occurs in a nonzero numerator or a denominator has bounded absolute norm.
-/
open scoped Classical NumberField
open NumberField RationalSections
open RationalSections.Localization (PrimeOf placeNorm)
noncomputable section
namespace ConcreteF.CRT

variable {k : Type*} [Field k] [NumberField k] {x : k} {B : ℕ}

theorem IntegralPair.inverse (pair : IntegralPair B x) (hx : x ≠ 0) :
    IntegralPair B x⁻¹ := by
  obtain ⟨a,b,hb,e,ha,h⟩ := pair
  have nb := (map_ne_zero_iff (algebraMap (𝓞 k) k) RingOfIntegers.coe_injective).mpr hb
  have na : a ≠ 0 :=
    (map_ne_zero_iff (algebraMap (𝓞 k) k) RingOfIntegers.coe_injective).mp
      (e.symm ▸ mul_ne_zero nb hx)
  exact ⟨b,a,na,by rw [e,mul_inv_cancel_right₀ hx], h, ha⟩

theorem IntegralPair.arch (pair : IntegralPair B x) :
    ArchBound (B ^ Module.finrank ℚ k) x := by
  obtain ⟨a,b,hb,e,ha,h⟩ := pair
  intro σ
  let f := fun τ : k →ₐ[ℚ] ℂ => ‖τ (algebraMap (𝓞 k) k b)‖
  let E := (Finset.univ : Finset (k →ₐ[ℚ] ℂ)).erase σ
  have hc : E.card + 1 = Module.finrank ℚ k :=
    (Finset.card_erase_add_one (Finset.mem_univ σ)).trans
      ((Finset.card_univ).trans (AlgHom.card ℚ k ℂ))
  have lower : 1 ≤ ∏ τ, f τ := by
    unfold f
    rw [product_formula]
    exact_mod_cast intNorm_pos hb
  have upper : (∏ τ ∈ E, f τ) ≤ (B : ℝ) ^ E.card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun τ _ => h τ)
  calc
    _ ≤ ‖σ x‖ * (∏ τ, f τ) := le_mul_of_one_le_right (norm_nonneg _) lower
    _ = ‖σ (algebraMap (𝓞 k) k a)‖ * (∏ τ ∈ E, f τ) := by
      rw [← Finset.mul_prod_erase _ f (Finset.mem_univ σ),e,map_mul,norm_mul]
      unfold E f
      ring
    _ ≤ (B:ℝ) * B ^ E.card :=
      mul_le_mul (ha σ) upper (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) (by positivity)
    _ = _ := by rw [Nat.cast_pow,← hc,pow_succ']

theorem IntegralPair.finite (pair : IntegralPair B x) (P : PrimeOf k) :
    placeNorm (.inr P) x ≤ ((B ^ Module.finrank ℚ k : ℕ) : ℝ) := by
  obtain ⟨a,b,hb,e,_,h⟩ := pair
  have nz : placeNorm (.inr P) (algebraMap (𝓞 k) k b) ≠ 0 :=
    ((placeNorm (.inr P)).pos_iff.mpr
      ((map_ne_zero_iff _ RingOfIntegers.coe_injective).mpr hb)).ne'
  have up := (finite_inverse P hb).trans (Nat.cast_le.mpr (intNorm_bound h))
  calc
    _ = placeNorm (.inr P) (algebraMap (𝓞 k) k a) *
          (placeNorm (.inr P) (algebraMap (𝓞 k) k b))⁻¹ := by
      rw [e,map_mul,mul_comm _ (placeNorm _ x),mul_inv_cancel_right₀ nz]
    _ ≤ _ := (mul_le_of_le_one_left (by positivity) (norm_integer _ _)).trans up

theorem IntegralPair.support (pair : IntegralPair B x) (hx : x ≠ 0) {P : PrimeOf k}
    (hne : placeNorm (.inr P) x ≠ 1) :
    Ideal.absNorm P.asIdeal ≤ B ^ Module.finrank ℚ k := by
  obtain ⟨a,b,hb,e,ha,h⟩ := pair
  have nb := (map_ne_zero_iff (algebraMap (𝓞 k) k) RingOfIntegers.coe_injective).mpr hb
  have na : a ≠ 0 :=
    (map_ne_zero_iff (algebraMap (𝓞 k) k) RingOfIntegers.coe_injective).mp
      (e.symm ▸ mul_ne_zero nb hx)
  by_cases h1 : a ∈ P.asIdeal
  · exact prime_divisor_bound na ha h1
  by_cases h2 : b ∈ P.asIdeal
  · exact prime_divisor_bound hb h h2
  have eq := (norm_one_iff P a).mpr h1
  rw [e, map_mul,(norm_one_iff P b).mpr h2,one_mul] at eq
  exact False.elim (hne eq)

theorem IntegralPair.clear (pair : IntegralPair B x) :
    ∃ y : 𝓞 k, algebraMap (𝓞 k) k y = ((B ^ Module.finrank ℚ k).factorial : k)*x := by
  obtain ⟨a,b,hb,e,_,h⟩ := pair
  have dvd := Nat.dvd_factorial (intNorm_pos hb) (intNorm_bound h)
  have lift : (intNorm b : 𝓞 k) ∣ ((B ^ Module.finrank ℚ k).factorial : 𝓞 k) :=
    Nat.cast_dvd_cast dvd
  obtain ⟨d,hd⟩ := dvd_trans (denominator_dvd b) lift
  refine ⟨d*a, ?_⟩
  rw [map_mul,e,←map_natCast (algebraMap (𝓞 k) k), hd, map_mul]
  ring

section
open Budget

def coefficientBound (t : ℕ) := dimD * T t t
def scalarBound (t : ℕ) := coefficientBound t ^ dimD
def clearing (t : ℕ) := (scalarBound t).factorial

theorem ground_dim : Module.finrank ℚ Ground = dimD :=
  Configuration.cyclotomic_dimension primeP_prime
    ((show 3 < 2^816 by decide +kernel).trans primeP_large)

theorem ground_pair {x : Ground} {t : ℕ} (ht : primeP ≤ t)
    (hx : RatFunc.C x ∈ opSet omegaK t) : IntegralPair (coefficientBound t) x := by
  have big : 3 < primeP := (show 3 < 2^816 by decide +kernel).trans primeP_large
  have min : 100 ≤ t := (show 100 ≤ 2^816 by decide +kernel).trans (primeP_large.le.trans ht)
  let _ : NeZero (3*primeP) := ⟨(Nat.mul_pos (by decide) primeP_prime.pos).ne'⟩
  have r : Reduction omegaK dimD :=
    ⟨by unfold dimD; omega, last_power big primeP_mod_three omegaK_primitive⟩
  exact coefficient_ratio omegaK_primitive
    (op_pair r (by unfold dimD; omega) min t _ hx)

theorem ground_clear {x : Ground} {t : ℕ} (ht : primeP ≤ t)
    (hx : RatFunc.C x ∈ opSet omegaK t) :
    ∃ y : 𝓞 Ground, algebraMap (𝓞 Ground) Ground y = (clearing t : Ground) * x := by
  have h := (ground_pair ht hx).clear
  rw [ground_dim] at h
  exact h

theorem ground_arch {x : Ground} {t : ℕ} (ht : primeP ≤ t)
    (hx : RatFunc.C x ∈ opSet omegaK t) (v : InfinitePlace Ground) :
    ‖v.embedding x‖ ≤ (scalarBound t : ℝ) := by
  have h := (ground_pair ht hx).arch v.embedding.toRatAlgHom
  rw [ground_dim] at h
  exact h

theorem ground_finite {x : Ground} {t : ℕ} (ht : primeP ≤ t)
    (hx : RatFunc.C x ∈ opSet omegaK t) (P : PrimeOf Ground) :
    placeNorm (.inr P) x ≤ (scalarBound t : ℝ) := by
  have h := (ground_pair ht hx).finite P
  rw [ground_dim] at h
  exact h

theorem ground_support {x : Ground} {t : ℕ} (ht : primeP ≤ t)
    (hx : RatFunc.C x ∈ opSet omegaK t) (nz : x ≠ 0) {P : PrimeOf Ground}
    (hne : placeNorm (.inr P) x ≠ 1) :
    Ideal.absNorm P.asIdeal ≤ scalarBound t := by
  have h := (ground_pair ht hx).support nz hne
  rw [ground_dim] at h
  exact h

end
#print axioms ground_clear
#print axioms ground_arch
#print axioms ground_support
end ConcreteF.CRT
