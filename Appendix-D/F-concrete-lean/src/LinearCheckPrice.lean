import LinearPair

/-! # Pricing every actual pole comparison at the earlier label depth -/
open scoped Classical
open ConcreteF.Final ConcreteF.Physical ConcreteF.Final.PoleData
open ExplicitCurve (P E)
noncomputable section
namespace ConcreteF.Windows.Second
set_option maxHeartbeats 1000000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

def feeDen (n m : ℕ) := 2^30*(n+1)*(8*(m+1))

theorem fee_bounds {n m a d : ℕ} (big : primeP ≤ a)
    (hn : n ≤ a) (hm : m ≤ a) (large : P a ≤ d) :
    16*(d:ℝ)⁻¹ ≤ (feeDen n m:ℝ)⁻¹ ∧ (d:ℝ)⁻¹ ≤ ((feeDen n m:ℝ)⁻¹)^2 ∧
      (feeDen n m:ℝ)⁻¹ ≤ 1 := by
  have h : 2^30 ≤ a := (by decide : 2^30 ≤ 2^34).trans (Price.big big)
  have pos : 0 < feeDen n m := by unfold feeDen; positivity
  have h1 := Regular.p100 big
  have s : 100*a ≤ a^2 := by rw [sq]; exact Nat.mul_le_mul_right _ h1
  have bound : feeDen n m ≤ a^5 := by
    unfold feeDen
    refine (Nat.mul_le_mul (Nat.mul_le_mul h (by omega : n+1 ≤ a^2))
      (by omega : 8*(m+1) ≤ a^2)).trans_eq (by ring)
  have p : 16*feeDen n m ≤ d := by
    refine (Nat.mul_le_mul (by omega : 16 ≤ a) bound).trans ?_
    rw [← pow_succ']
    exact (Row.Sc.pow_le_P h1 (by decide)).trans large
  have q : (feeDen n m)^2 ≤ d :=
    (Nat.pow_le_pow_left bound _).trans ((pow_mul a 5 2).symm.le.trans
      ((Row.Sc.pow_le_P h1 (by decide)).trans large))
  have dp : (0:ℝ) < d := Nat.cast_pos.mpr (by omega)
  have z : (0:ℝ) < feeDen n m := Nat.cast_pos.mpr pos
  refine ⟨?_,?_,inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr pos)⟩
  · rw [←div_eq_mul_inv,←one_div,div_le_div_iff₀ dp z,one_mul]
    exact_mod_cast p
  rw [inv_pow]
  exact inv_anti₀ (by positivity) (by exact_mod_cast q)

theorem fee_eq (n m : ℕ) :
    allowance / ((n:ℝ)+1) / (8*((m:ℝ)+1)) = (feeDen n m:ℝ)⁻¹ := by
  unfold allowance feeDen
  push_cast
  simp only [div_eq_mul_inv, mul_inv, one_mul]
  norm_num

variable {T : Table Ground} {x y : ℕ} {a : First T x} (b : Second a y)

def rayStart := jump 11001 b.clock
def rayLast := jump 50000 b.clock

theorem periods_early : E b.scales.d ≤ jump 11000 b.clock :=
  (Price.budget ((P_le_jump 10000 _).trans (jump_twice 10000 _))).trans
    (jump_order (by decide) _)

theorem period_price (v : b.scales.V) :
    16*LinearChild.loss b.rayStart ≤ b.scales.periodLoss v ∧
    LinearChild.loss b.rayStart ≤ (b.scales.periodLoss v)^2 ∧ b.scales.periodLoss v ≤ 1 := by
  have hi := b.scales.big
  have size := b.cost.sizes v
  have le := b.cost.count.trans (E.grows b.scales.d)
  have r := fee_bounds (hi.trans (E.grows _)) le size.2.1
    ((P.mono b.periods_early).trans ((P_le_jump 11000 _).trans (jump_twice _ _)))
  unfold Scales.periodLoss Table.checkLoss Physical.perPlace
  rw [fee_eq]
  exact r

#print axioms period_price
end ConcreteF.Windows.Second
