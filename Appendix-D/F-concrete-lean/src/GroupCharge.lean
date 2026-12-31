import GroupMatch

/-! A bounded witness for the full quadratic group supplies both its
quadratic chart and the linear restriction used in the starred case. -/
open scoped Classical
open ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy
open ConcreteF.TriEnergy.Residual.FixedField (sites sites_mono)
open RationalSections.Localization (AllPlaces placeNorm)
open ExplicitCurve (E)
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 950000
set_option maxRecDepth 4600
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
open Counts (cutoffDepth)

variable {T : Table Ground} {J : Type} [Fintype J] {t x j0 : ℕ}
open RatFunc (X C)
open ConcreteF.SecondChart
open Horizontal
open Regular
open LinearChild (loss pos Menu active)
open RationalSections.Localization (PrimeOf)
open ConcreteF.TriEnergy.Positive (pad_in)
variable {w p : ℕ} {τ : ℝ}

theorem root_cost (big : primeP ≤ w) (le : jump 1000 w ≤ t) :
    Real.sqrt (Real.sqrt (Counts.loss t)) ≤ (loss w)^5 := by
  have cap : w^20 ≤ t := (Row.Sc.pow_le_P (p100 big) (by decide : 20 ≤ 125)).trans
    ((P_le_jump 1000 _).trans le)
  have low := pos big
  have h : Counts.loss t ≤ (loss w)^20 := by
    unfold Counts.loss loss
    rw [inv_pow]
    exact inv_anti₀ (pow_pos (Nat.cast_pos.mpr (primeP_prime.pos.trans_le big)) _) (by exact_mod_cast cap)
  refine Real.sqrt_le_iff.mpr ⟨by positivity, Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩⟩
  simpa only [←pow_mul] using h

theorem charge_cost (big : primeP ≤ w) (le : jump 1000 w ≤ t) (ht : loss w ≤ τ) :
    charge t τ ≤ loss w := by
  have hp := pos big
  have bound : 132*loss w ≤ 1 := by
    have low : (132:ℝ) ≤ w := by exact_mod_cast (by have := huge big; omega : 132 ≤ w)
    rw [loss,←div_eq_mul_inv]
    exact div_le_one_of_le₀ low (Nat.cast_nonneg _)
  unfold charge
  rw [div_le_iff₀ (pow_pos (hp.trans_le ht) _)]
  refine (mul_le_mul_of_nonneg_left (root_cost big le) (by norm_num : (0:ℝ) ≤ 132)).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le ht 3) hp.le))
  linarith only [mul_le_mul_of_nonneg_right bound (pow_nonneg hp.le 4)]

theorem final_price (big : primeP ≤ p) (qw : fine p ≤ w) (wt : jump 1000 w ≤ t)
    (ht : loss w ≤ τ) :
    4*loss (fine p) + 18*charge t τ ≤ loss (jump 10 p) := by
  have hp := big.trans ((jump 10).grows p)
  have hi : primeP ≤ fine p := big.trans ((jump 20).grows p)
  have low : ExplicitCurve.P (jump 10 p) ≤ fine p :=
    (P_le_jump 0 _).trans (jump_comp (by decide) (by decide))
  have price : 22*loss (fine p) ≤ loss (jump 10 p) := by
    simpa using multiplied_inv hp ((by decide : 22 ≤ 100).trans (p100 hp)) low
  have a : charge t τ ≤ loss (fine p) :=
    (charge_cost (hi.trans qw) wt ht).trans (WordEst.inv_mono (p100 hi) qw)
  linarith only [price,a]

#print axioms final_price
end ConcreteF.Windows.Observe
