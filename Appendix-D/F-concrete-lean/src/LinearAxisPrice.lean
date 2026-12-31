import LinearIntegrate

open scoped Classical
open ExplicitCurve (P E)
open ConcreteF.Child (rate reps loss)
open ConcreteF.CRT
open ConcreteF.Windows.Regular (Rate p100)
noncomputable section
open ConcreteF.Windows.Second.LineTest
namespace ConcreteF.Windows.Second.AxisPrice
set_option maxHeartbeats 1500000
set_option maxRecDepth 4800
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {T : Table Ground} {x y : ℕ} {a : First T x} (b : Second a y)
open ConcreteF.Windows.Second
def prim := jump 12000 b.clock
def secnd := jump 13000 b.clock
def amount := jump 14000 b.clock
def stepOne := ((prim b):ℝ)⁻¹
def stepTwo := ((secnd b):ℝ)⁻¹
def sideLevel := Support.level b.rayUnit
def requested := ((amount b):ℝ)⁻¹

theorem level_budget : jump 10008 b.rayUnit ≤ (prim b) :=
  ((jump 10008).mono (show b.rayUnit ≤ jump 11003 b.clock from le_rfl)).trans (jump_comp (by decide) (by decide))
theorem prim_big : primeP ≤ (prim b) :=
  (b.ray_big.trans b.ray_unit).trans (((jump 10008).grows _).trans (level_budget b))
theorem to_secnd : E (prim b) ≤ (secnd b) :=
  ((E_le_jump 12000 _).trans (jump_twice 12000 _)).trans (jump_order (by decide) _)
theorem secnd_big : primeP ≤ (secnd b) :=
  (prim_big b).trans ((E.grows _).trans (to_secnd b))
theorem to_amount : E (secnd b) ≤ (amount b) :=
  ((E_le_jump 13000 _).trans (jump_twice 13000 _)).trans (jump_order (by decide) _)
theorem amount_big : primeP ≤ (amount b) :=
  (secnd_big b).trans ((E.grows _).trans (to_amount b))
theorem prim_level : (stepOne b) ≤ (sideLevel b) :=
  WordEst.inv_mono (p100 ((b.ray_big.trans b.ray_unit).trans ((jump 10008).grows _))) (level_budget b)
theorem secnd_level : (stepTwo b) ≤ (sideLevel b) :=
  (WordEst.inv_mono (p100 (prim_big b)) ((E.grows _).trans (to_secnd b))).trans (prim_level b)

theorem second_pay :
    (reps (stepTwo b) (sideLevel b):ℝ)^2*(12*b.fee) ≤ (stepTwo b) := by
  rw [← Nat.cast_pow]
  have high := (secnd_big b)
  have paid : P (E (secnd b)) ≤ b.feeSize :=
    (P.mono (to_amount b)).trans ((P_le_jump 0 _).trans (jump_comp (by decide) (by decide)))
  exact ratio_charge high (E.grows _) paid (count_rate high (secnd_level b)).2.1 (by norm_num) le_rfl

theorem first_pay :
    (reps (stepOne b) (sideLevel b):ℝ)^2*(2*(stepTwo b)) ≤ (stepOne b) := by
  rw [← Nat.cast_pow]
  have high := (prim_big b)
  have len : E (prim b) ≤ jump 12001 b.clock := (E_le_jump 12000 _).trans (jump_twice _ _)
  have paid : P (E (prim b)) ≤ (secnd b) :=
    (P.mono len).trans ((P_le_jump 0 _).trans (jump_comp (by decide) (by decide)))
  exact ratio_charge high (E.grows _) paid (count_rate high (prim_level b)).2.1 (by norm_num) (by norm_num)

theorem total_pay :
    (stepOne b) + (reps (stepOne b) (sideLevel b):ℝ)^2 *
      ((stepTwo b) + (reps (stepTwo b) (sideLevel b):ℝ)^2 * (12*b.fee)) ≤ 3*(stepOne b) := by
  have le := mul_le_mul_of_nonneg_left (second_pay b) (sq_nonneg (reps (stepOne b) (sideLevel b):ℝ))
  linarith only [le,(first_pay b),show 0 ≤ (stepOne b) by unfold stepOne; positivity]

theorem names_pay : (Fintype.card (Two.Index b.rayFlat):ℝ)*(3*(stepOne b)) ≤ b.rayError := by
  have high := b.ray_big
  have many : Fintype.card (Two.Index b.rayFlat) ≤ jump 11003 b.clock :=
    (Support.card_low high ((jump 10003).grows _)).trans
      (((jump 10005).mono b.ray_cap).trans (jump_comp (by decide) (by decide)))
  have price : P (jump 11003 b.clock) ≤ (prim b) :=
    (P_le_jump 0 _).trans (jump_comp (by decide) (by decide))
  have pv := high.trans (b.ray_cap.trans (jump_order (by decide : 11002 ≤ 11003) _))
  exact ratio_charge pv le_rfl price many (by norm_num : (0:ℝ) ≤ 3) (by norm_num)

#print axioms names_pay
end ConcreteF.Windows.Second.AxisPrice
