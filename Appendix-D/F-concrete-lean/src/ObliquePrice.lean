import ObliqueCount

/-!
# Prices for the two returns

Each allowance is chosen after the preceding number of ratios is
known. These bounds also include the final union over the possible
extra representatives. All choices here precede the affine sampling.
-/
open scoped Classical
open ExplicitCurve (P E)
open ConcreteF.Child (rate reps loss)
open ConcreteF.CRT
open ConcreteF.Windows.Regular (Rate p100)
noncomputable section
namespace ConcreteF.Windows.Second
set_option maxHeartbeats 1150000
set_option maxRecDepth 4200
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

variable {u v d n m : ℕ} {τ : ℝ}

theorem count_rate (big : primeP ≤ u) (tp : (u:ℝ)⁻¹ ≤ τ) :
    reps (u:ℝ)⁻¹ τ ≤ E u ∧ (reps (u:ℝ)⁻¹ τ)^2 ≤ E u ∧
      (E u:ℝ)⁻¹ ≤ rate (u:ℝ)⁻¹ τ := by
  have hi := p100 big
  have a := Rate.small big (le_refl (u:ℝ)⁻¹)
  have h := Rate.small big tp
  have c := Child.reps_cost big a h
  have q := c.pow (Within.start c.base c.base)
  have e := (a.multiply h).by_num (n:=4) 4 (by norm_num) (by decide) (by omega)
  exact ⟨c.pay (by omega),q.pay (by omega),e.lower (by omega)⟩

theorem ratio_charge (big : primeP ≤ u) (uv : u ≤ v) (sv : P v ≤ d)
    (mn : n ≤ v) {a : ℝ} (_ha : 0 ≤ a) (top : a ≤ 12) :
    (n:ℝ)*(a*(d:ℝ)⁻¹) ≤ (u:ℝ)⁻¹ := by
  have high := (p100 big).trans uv
  have cu : (n*12)*u ≤ d := by
    calc
      _ ≤ (v*v)*v := Nat.mul_le_mul (Nat.mul_le_mul mn (by omega)) uv
      _ = v^3 := by ring
      _ ≤ P v := Row.Sc.pow_le_P high (by decide)
      _ ≤ _ := sv
  have up : (0:ℝ) < u := Nat.cast_pos.mpr (primeP_prime.pos.trans_le big)
  have dp : (0:ℝ) < d := up.trans_le (Nat.cast_le.mpr (uv.trans ((P.grows _).trans sv)))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right top (by positivity))
    (Nat.cast_nonneg n)).trans ?_
  rw [←mul_assoc,←div_eq_mul_inv,←one_div,div_le_div_iff₀ dp up,one_mul]
  exact_mod_cast cu

variable {T : Table Ground} {x y : ℕ} {a : First T x} (b : Second a y)

def prim := jump 11000 b.clock
def secnd := jump 13000 b.clock
def amount := jump 14000 b.clock
def stepOne := (b.prim:ℝ)⁻¹
def stepTwo := (b.secnd:ℝ)⁻¹
def sideLevel := Support.level b.flatDepth
def requested := (b.amount:ℝ)⁻¹

theorem level_budget : jump 10008 b.flatDepth ≤ b.prim :=
  ((jump 10008).mono b.flat_cap).trans (jump_comp (by decide) (by decide))
theorem prim_big : primeP ≤ b.prim :=
  b.flat_large.trans (((jump 10008).grows _).trans b.level_budget)
theorem to_secnd : E b.prim ≤ b.secnd :=
  ((E_le_jump 11000 _).trans (jump_twice 11000 _)).trans (jump_order (by decide) _)
theorem secnd_big : primeP ≤ b.secnd :=
  b.prim_big.trans ((E.grows _).trans b.to_secnd)
theorem to_amount : E b.secnd ≤ b.amount :=
  ((E_le_jump 13000 _).trans (jump_twice 13000 _)).trans (jump_order (by decide) _)
theorem amount_big : primeP ≤ b.amount :=
  b.secnd_big.trans ((E.grows _).trans b.to_amount)
theorem prim_level : b.stepOne ≤ b.sideLevel :=
  WordEst.inv_mono (p100 (b.flat_large.trans ((jump 10008).grows _))) b.level_budget
theorem secnd_level : b.stepTwo ≤ b.sideLevel :=
  (WordEst.inv_mono (p100 b.prim_big) ((E.grows _).trans b.to_secnd)).trans b.prim_level

theorem second_pay :
    (reps b.stepTwo b.sideLevel:ℝ)^2*(12*b.fee) ≤ b.stepTwo := by
  rw [← Nat.cast_pow]
  have high := b.secnd_big
  have paid : P (E b.secnd) ≤ b.feeSize :=
    (P.mono b.to_amount).trans ((P_le_jump 0 _).trans (jump_comp (by decide) (by decide)))
  exact ratio_charge high (E.grows _) paid (count_rate high b.secnd_level).2.1 (by norm_num) le_rfl

theorem first_pay :
    (reps b.stepOne b.sideLevel:ℝ)^2*(2*b.stepTwo) ≤ b.stepOne := by
  rw [← Nat.cast_pow]
  have high := b.prim_big
  have len : E b.prim ≤ jump 11001 b.clock := (E_le_jump 11000 _).trans (jump_twice _ _)
  have paid : P (E b.prim) ≤ b.secnd :=
    (P.mono len).trans ((P_le_jump 0 _).trans (jump_comp (by decide) (by decide)))
  exact ratio_charge high (E.grows _) paid (count_rate high b.prim_level).2.1 (by norm_num) (by norm_num)

theorem total_pay :
    b.stepOne + (reps b.stepOne b.sideLevel:ℝ)^2 *
      (b.stepTwo + (reps b.stepTwo b.sideLevel:ℝ)^2 * (12*b.fee)) ≤ 3*b.stepOne := by
  have le := mul_le_mul_of_nonneg_left b.second_pay (sq_nonneg (reps b.stepOne b.sideLevel:ℝ))
  linarith only [le,b.first_pay,show 0 ≤ b.stepOne by unfold stepOne; positivity]

theorem names_pay : (Fintype.card (Two.Index b.flatDepth):ℝ)*(3*b.stepOne) ≤ loss := by
  have high := b.flat_large
  have many : Fintype.card (Two.Index b.flatDepth) ≤ jump 10006 b.clock :=
    (Support.card_low high ((jump 10003).grows _)).trans
      (((jump 10005).mono b.flat_cap).trans (jump_comp (by decide) (by decide)))
  have price : P (jump 10006 b.clock) ≤ b.prim :=
    (P_le_jump 0 _).trans (jump_comp (by decide) (by decide))
  have pv := high.trans (b.flat_cap.trans (jump_order (by decide : 10005 ≤ 10006) _))
  exact (ratio_charge pv le_rfl price many (by norm_num : (0:ℝ) ≤ 3) (by norm_num)).trans
    (Child.loss_low pv)

#print axioms total_pay
#print axioms names_pay
end ConcreteF.Windows.Second
