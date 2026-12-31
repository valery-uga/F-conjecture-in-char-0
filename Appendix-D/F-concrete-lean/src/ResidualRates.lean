import ResidualAdaptive
import StarsCert

/-!
# Quantitative parameters for the one-place comparison

A single lower bound x⁻¹ on the requested thresholds controls the
translation-exclusion loss. The star test fixes the resulting translation
precision before the arithmetic tree is built. Thus the latter can use
a common power-law rate at every node.
-/
open scoped Classical NumberField
open NumberField RationalSections ExplicitCurve
open ConcreteF.CRT ConcreteF.CRT.Lattice
open ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy.Tree ConcreteF.TriEnergy.Signed
noncomputable section
namespace ConcreteF.TriEnergy.Residual.FixedField
set_option exponentiation.threshold 2048
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000
attribute [local irreducible] ConcreteF.dimD ConcreteF.primeP

def starInput (x : ℕ) := (x^6)^14
def frameSize (x : ℕ) := Row.maxCost (starInput x)
def starRate (x : ℕ) := Row.precisionAt (starInput x)
def frameRate (A : ℕ) := ((A:ℝ)^207)⁻¹
def frameDepth (K : Size) (x : ℕ) := H 1 (H 0 K) (E (frameSize x))
def exclusionLoss (τ δ : ℝ) := (δ/10^6/4)*(separationLevel (level τ δ) (δ/10^6))^2

variable {x A d : ℕ} {α τ δ η η₀ : ℝ} {K : Size}

theorem star_ge (x : ℕ) : x ≤ starInput x :=
  (Nat.le_self_pow (by decide : 6 ≠ 0) x).trans (Nat.le_self_pow (by decide) _)

theorem frame_ge (x : ℕ) : starInput x ≤ frameSize x := amplitude_grows _

theorem frame_big (big : primeP ≤ x) : primeP ≤ frameSize x :=
  big.trans ((star_ge x).trans (frame_ge x))

theorem star_paid (big : primeP ≤ x) : starInput x ≤ E x := by
  have high := million big
  have low := primeP_prime.two_le.trans big
  have b := Within.start low (Nat.le_refl x)
  exact ((b.pow (b.weaken (show 6 ≤ x by omega))).pow
    (b.weaken (show 14 ≤ x by omega))).pay low

theorem star_precision (big : primeP ≤ x) : (frameSize x:ℝ)⁻¹ ≤ starRate x :=
  Row.precision_lower (((by decide : 100 ≤ 10^6).trans (million big)).trans (star_ge x))

theorem loss_bounds (ht : 0 < τ) (ht1 : τ ≤ 1) (hd : 0 < δ) (hd1 : δ ≤ 1) :
    exclusionLoss τ δ ∈ Set.Ioc (0:ℝ) 1 := by
  obtain ⟨h,h1⟩ := level_bounds ht ht1 hd hd1
  have pos : 0 < δ/10^6 := by positivity
  have small : δ/10^6 ≤ 1 := by linarith only [hd1]
  have big := (separationL_bounds h h1 pos small).1
  have l : 0 < separationL (level τ δ) (δ/10^6) := by linarith only [big]
  have u : 0 < separationLevel (level τ δ) (δ/10^6) := by unfold separationLevel; positivity
  have top : separationLevel (level τ δ) (δ/10^6) ≤ 1 := by
    rw [separationLevel,div_le_iff₀ (by positivity)]
    linarith only [big,h1]
  exact ⟨mul_pos (by positivity) (pow_pos u _),
    mul_le_one₀ (by linarith only [small]) (sq_nonneg _) (pow_le_one₀ u.le top)⟩

theorem loss_inverse (big : primeP ≤ x) (ht : (x:ℝ)⁻¹ ≤ τ) (hd : (x:ℝ)⁻¹ ≤ δ) :
    (exclusionLoss τ δ)⁻¹ ≤ starInput x := by
  have high := million big
  obtain ⟨l,p,_⟩ := cut_input_lower high ht hd ht
  let C := ((x^6 : ℕ):ℝ)
  have low : 128 ≤ x^6 := (show 128 ≤ x by omega).trans (Nat.le_self_pow (by decide) _)
  have c : 128 ≤ C := by unfold C; exact_mod_cast low
  have pos : 0 < C := by linarith only [c]
  have s : separationL (level τ δ) (δ/10^6) ≤ C^4 :=
    clip_ceiling_upper low l p (by norm_num) (by linarith only [c])
  have L : (level τ δ)⁻¹ ≤ C := (inv_anti₀ (inv_pos.mpr pos) l).trans_eq (inv_inv _)
  have P : (δ/10^6)⁻¹ ≤ C := (inv_anti₀ (inv_pos.mpr pos) p).trans_eq (inv_inv _)
  have den : (separationLevel (level τ δ) (δ/10^6))⁻¹ ≤ C^6 := by
    rw [separationLevel,inv_div,div_eq_mul_inv]
    calc
      _ ≤ (C*C^4)*C := mul_le_mul
        (mul_le_mul (by linarith only [c]) s (Nat.cast_nonneg _) pos.le)
        L (inv_nonneg.mpr ((inv_pos.mpr pos).le.trans l)) (by positivity)
      _ = _ := by ring
  have dpos := (inv_pos.mpr pos).trans_le p
  have lpos := (inv_pos.mpr pos).trans_le l
  have rpos : 0 ≤ separationLevel (level τ δ) (δ/10^6) :=
    div_nonneg lpos.le (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
  rw [exclusionLoss,mul_inv,← inv_pow,inv_div,div_eq_mul_inv]
  calc
    _ ≤ (C*C)*(C^6)^2 := mul_le_mul
      (mul_le_mul (by linarith only [c]) P (by positivity) pos.le)
      (pow_le_pow_left₀ (inv_nonneg.mpr rpos) den _) (sq_nonneg _) (by positivity)
    _ = _ := by rw [starInput,Nat.cast_pow]; change _ = C^14; ring

theorem rate_pos (big : primeP ≤ A) : 0 < frameRate A :=
  inv_pos.mpr (pow_pos (budget_pos big) _)

theorem rate_paid (big : primeP ≤ A) : (frameRate A)⁻¹ ≤ E A := by
  have lo := primeP_prime.two_le.trans big
  have high := million big
  rw [frameRate,inv_inv]
  exact_mod_cast ((Within.start lo (Nat.le_refl A)).pow
    (Within.start lo (show 207 ≤ A by omega))).pay (Nat.le_trans (by decide) lo)

theorem rate_coverage (big : primeP ≤ A) (ha : (A:ℝ)⁻¹ ≤ α) :
    frameRate A ≤ (α^3/2^16)/1024 := by
  have pos := budget_pos big
  have c : 2^16*(1024:ℝ) ≤ A := by
    exact_mod_cast (show 2^16*1024 ≤ 2^816 by decide +kernel).trans (primeP_large.le.trans big)
  have le : (1:ℝ) ≤ A := by linarith only [c]
  rw [frameRate,le_div_iff₀ (by norm_num),le_div_iff₀ (by norm_num),mul_assoc,mul_comm (1024:ℝ)]
  calc
    _ ≤ ((A:ℝ)^207)⁻¹*A := mul_le_mul_of_nonneg_left c (by positivity)
    _ = ((A:ℝ)^206)⁻¹ := by field_simp
    _ ≤ α^3 := by
      rw [← inv_pow]
      exact (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ le)
        (by decide : 3 ≤ 206)).trans (pow_le_pow_left₀ (by positivity) ha _)

theorem rate_motion (big : primeP ≤ A)
    (ht : (A:ℝ)⁻¹ ≤ τ) (hd : (A:ℝ)⁻¹ ≤ δ) (he : (A:ℝ)⁻¹ ≤ η₀) (hz : (A:ℝ)⁻¹ ≤ η) :
    frameRate A ≤ (workPrecision τ δ η₀ η)^2/4096 := by
  have pos := budget_pos big
  have high := million big
  have c : (4096:ℝ) ≤ A := by exact_mod_cast (show 4096 ≤ A by omega)
  have p : ((A:ℝ)^103)⁻¹ ≤ workPrecision τ δ η₀ η :=
    Signed.precision_lower high ht hd he hz
  rw [frameRate,le_div_iff₀ (by norm_num)]
  calc
    _ ≤ ((A:ℝ)^207)⁻¹*A := mul_le_mul_of_nonneg_left c (by positivity)
    _ = (((A:ℝ)^103)⁻¹)^2 := by rw [inv_pow,← pow_mul]; field_simp
    _ ≤ _ := pow_le_pow_left₀ (by positivity) p _

#print axioms loss_inverse
#print axioms rate_coverage
#print axioms rate_motion
end ConcreteF.TriEnergy.Residual.FixedField
