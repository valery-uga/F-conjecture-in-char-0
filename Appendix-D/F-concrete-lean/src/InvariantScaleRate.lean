import InvariantScaleAverage
import ResidualRegular

/-! # Rates for the invariant scaling test -/
open scoped Classical
open ExplicitCurve
open ConcreteF.CRT ConcreteF.CRT.Lattice ConcreteF.Final
open ConcreteF.TriEnergy ConcreteF.TriEnergy.Signed
open ConcreteF.TriEnergy.Residual.FixedField
open ConcreteF.JointWindow (UnitVector Across)
noncomputable section
namespace ConcreteF.Windows.Invariant
set_option maxHeartbeats 1100000
set_option maxRecDepth 4600
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

def drift (X : ℕ) := ((X:ℝ)^60)⁻¹
def steps (X : ℕ) := X^121
def levelAt (s : ℕ) (δ : ℝ) := Signed.level (s:ℝ)⁻¹ δ
variable {u s X : ℕ} {δ : ℝ}

theorem payment (big : primeP ≤ X) :
    Regular.Rate X 1 (drift X) ∧ drift X ≤ 1 ∧ 1 < (steps X:ℝ)*(drift X)^2 ∧
    12*drift X ≤ ((X:ℝ)^48)⁻¹ := by
  have high := million big
  have low := primeP_prime.two_le.trans big
  have h := (Within.start low (Nat.le_refl X)).pow (Within.start low (show 60 ≤ X by omega))
  have xp := budget_pos big
  have x1 : (1:ℝ) < X := by linarith only [budget_real big]
  have hh := Regular.Rate.of_inv h (pow_pos (primeP_prime.pos.trans_le big) _)
  rw [Nat.cast_pow] at hh
  refine ⟨hh,inv_le_one_of_one_le₀ (one_le_pow₀ x1.le),?_,?_⟩
  · rw [steps,Nat.cast_pow,drift,inv_pow,← pow_mul]
    exact x1.trans_eq (by field_simp)
  rw [drift,← div_eq_mul_inv,le_inv_comm₀ (by positivity) (by positivity)]
  field_simp
  have low' := le_self_pow₀ x1.le (show (12:ℕ) ≠ 0 by decide)
  nlinarith only [budget_real big,low']

theorem input_pay (big : primeP ≤ s) (hd : (s:ℝ)⁻¹ ≤ δ) (hd1 : δ ≤ 1) :
    0 < levelAt s δ ∧ levelAt s δ ≤ (s:ℝ)⁻¹ ∧
    12 * drift (frameSize s) ≤ starRate s ∧
    64*(1+separationL (levelAt s δ) (δ/10^6))*(4*drift (frameSize s)) ≤
      (δ/10^6)*(levelAt s δ)^2 := by
  have hi := frame_big big
  have hr := (payment hi).2.2.2
  have p := budget_pos big
  have h1 : (s:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [budget_real big])
  have pos := inv_pos.mpr p
  have hδ := pos.trans_le hd
  have lvl := level_bounds pos h1 hδ hd1
  have c := (clipSize_bounds pos h1 hδ hd1).1
  have cx : 0 < clipSize (s:ℝ)⁻¹ δ := by linarith only [c]
  have cp : 0 < drift (frameSize s) := (payment hi).1.pos
  have x1 : (1:ℝ) ≤ frameSize s := by linarith only [budget_real hi]
  have inv := reciprocal_frame big
  have cut := cut_error_lower (million hi) inv (inv.trans hd) (star_precision big)
  have top : 4*drift (frameSize s) ≤ cutError (s:ℝ)⁻¹ δ (starRate s) :=
    (by linarith only [cp,hr] : 4*drift (frameSize s) ≤ ((frameSize s:ℝ)^48)⁻¹).trans cut
  refine ⟨lvl.1,?_,hr.trans ((inv_anti₀ (budget_pos hi)
    (le_self_pow₀ x1 (by decide))).trans (star_precision big)),?_⟩
  · rw [levelAt,Signed.level,Signed.beta,div_le_iff₀ (by norm_num),
      div_le_iff₀ (by positivity)]
    nlinarith only [c,pos,mul_le_mul_of_nonneg_left c pos.le]
  have upper := top.trans (min_le_right _ _)
  have nonneg : 0 ≤ separationL (levelAt s δ) (δ/10^6) := Nat.cast_nonneg _
  rw [mul_comm]
  exact (le_div_iff₀ (by positivity : 0 < 64*(1+separationL (levelAt s δ) (δ/10^6)))).mp upper

theorem drift_low (big : primeP ≤ X) :
    (E X:ℝ)⁻¹ ≤ (drift X)^2 ∧ steps X ≤ E X := by
  have hi := million big
  have lo := primeP_prime.two_le.trans big
  have b := Within.start lo (Nat.le_refl X)
  have pow (n : ℕ) (h : n ≤ X) := (b.pow (Within.start lo h)).pay (primeP_prime.pos.trans_le big)
  rw [drift,inv_pow,← pow_mul]
  exact ⟨inv_anti₀ (pow_pos (budget_pos big) _) (by exact_mod_cast pow (60*2) (by omega)),
    pow 121 (by omega)⟩

#print axioms input_pay
#print axioms drift_low
end ConcreteF.Windows.Invariant
