import CRTLatticePlanData

/-!
# Geometric bound for the cumulative lengths of the amplitude words

Both the radial exponent and the new length are affine functions of
the sum of the previous lengths, up to rounding. The initial sum is
one. This gives a single geometric majorant.
-/
open scoped Classical
open ExplicitCurve
open ConcreteF.CRT ConcreteF.CRT.Lattice
open ConcreteF.TriEnergy.Tree
open ConcreteF.TriEnergy.Tree.Lengths
noncomputable section
namespace ConcreteF.TriEnergy.Residual.FixedField
namespace PlanSize
set_option maxRecDepth 3900
set_option maxHeartbeats 1200000
attribute [local irreducible] ConcreteF.dimD ConcreteF.primeP

variable {a t u : ℝ} {m n b N B C q j : ℕ}

theorem ceil_bound (ha : 0 ≤ a) (upper : a ≤ m) (inv : t⁻¹ ≤ n) :
    ⌈a/t⌉₊ ≤ m*n := by
  apply Nat.ceil_le.mpr
  rw [div_eq_mul_inv,Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_left inv ha).trans
    (mul_le_mul_of_nonneg_right upper (Nat.cast_nonneg _))

def factor (N B C q : ℕ) := 1 + 10*(1+(C+2*B)*(3*N))*q + 1

theorem exponent_increase (inv : u⁻¹ ≤ q) {y : ℕ} (hy : 1 ≤ y) :
    y + (⌈(10:ℝ)*(↑(1+(C+2*B*y)*(3*N) : ℕ))/u⌉₊ + 1) ≤ factor N B C q * y := by
  let z := 1+(C+2*B*y)*(3*N)
  have ceil : ⌈(10:ℝ)*(z:ℝ)/u⌉₊ ≤ 10*z*q :=
    ceil_bound (by positivity) (by rw [Nat.cast_mul,Nat.cast_ofNat]) inv
  have a : C+2*B*y ≤ (C+2*B)*y := by
    rw [Nat.add_mul]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hy) _
  have h : z ≤ (1+(C+2*B)*(3*N))*y := by
    refine (Nat.add_le_add hy (Nat.mul_le_mul_right _ a)).trans_eq ?_
    ring
  calc
    _ ≤ y+(10*((1+(C+2*B)*(3*N))*y)*q+y) :=
      Nat.add_le_add_left (Nat.add_le_add
        (ceil.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h))) hy) _
    _ = _ := by unfold factor; ring

theorem exponent_power (N B C : ℕ) (inv : u⁻¹ ≤ q) (j : ℕ) :
    1 ≤ (exponents N B C u j).2 ∧
      (exponents N B C u j).2 ≤ (factor N B C q)^j := by
  induction j with
  | zero => simp only [exponents,pow_zero,le_refl,and_self]
  | succ i ih =>
    rw [exponents,pow_succ']
    exact ⟨ih.1.trans (Nat.le_add_right _ _),
      (exponent_increase inv ih.1).trans (Nat.mul_le_mul_left _ ih.2)⟩

theorem exponent_price (min : 100 ≤ b) (hN : N ≤ b) (hB : B ≤ b)
    (hC : C ≤ b) (hq : q ≤ b) (inv : u⁻¹ ≤ q) (hj : j ≤ b) :
    (exponents N B C u j).2 ≤ E b ∧
    C + 2*B*(exponents N B C u j).2 ≤ E b := by
  have lo : 2 ≤ b := by omega
  have one := Within.start lo (by omega : 1 ≤ b)
  have two := Within.start lo lo
  have three := Within.start lo (by omega : 3 ≤ b)
  have ten := Within.start lo (by omega : 10 ≤ b)
  have val := Within.start lo hC
  have size := two.mul (Within.start lo hB)
  have r := one.add ((val.add size).mul (three.mul (Within.start lo hN)))
  have f : Within b 10 (factor N B C q) :=
    ((one.add ((ten.mul r).mul (Within.start lo hq))).add one).grow (by decide)
  have y := (f.pow (Within.start lo hj)).weaken (exponent_power N B C inv j).2
  exact ⟨y.pay (by omega),(val.add (size.mul y)).pay (by omega)⟩

variable {S : Type} [Fintype S]

def unitCap (S : Type) [Fintype S] (b : ℕ) := 100*(Fintype.card S)^2*b

theorem unit_bound (S : Type) [Fintype S] (tol : t⁻¹ ≤ b) :
    (unitRate S t)⁻¹ ≤ unitCap S b := by
  rw [unitRate,inv_div,div_eq_mul_inv,unitCap,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left tol (by positivity)

theorem stage_limits (big : 100 ≤ b) (cap : Fintype.card S ≤ b)
    (ht : 0 < t) (tol : t⁻¹ ≤ b) :
    countLevels S t ≤ E b ∧ countStages S t ≤ E b ∧ unitCap S b ≤ E b := by
  have lo : 2 ≤ b := by omega
  have one := Within.start lo (by omega : 1 ≤ b)
  have two := Within.start lo lo
  have four := Within.start lo (by omega : 4 ≤ b)
  have c := Within.start lo cap
  have y := Within.start lo (Nat.le_refl _)
  have q := ((Within.start lo big).mul (c.pow two)).mul y
  have u : 0 ≤ (unitRate S t)⁻¹ := by unfold unitRate; positivity
  have inv : ((unitRate S t)^2)⁻¹ ≤ ((unitCap S b ^ 2 : ℕ):ℝ) := by
    rw [← inv_pow,Nat.cast_pow]
    exact pow_le_pow_left₀ u (unit_bound S tol) _
  have f : ⌈4 * (Fintype.card S:ℝ) / t⌉₊ ≤ 4 * Fintype.card S * b :=
    ceil_bound (by positivity) (by rw [Nat.cast_mul,Nat.cast_ofNat]) tol
  have g : ⌈2 * (Fintype.card S:ℝ) / (unitRate S t)^2⌉₊ ≤ 2*Fintype.card S*unitCap S b^2 :=
    ceil_bound (by positivity) (by rw [Nat.cast_mul,Nat.cast_ofNat]) inv
  exact ⟨((((four.mul c).mul y).weaken f).add one).pay (by omega),
         ((((two.mul c).mul (q.pow two)).weaken g).add one).pay (by omega),q.pay (by omega)⟩

#print axioms exponent_price
#print axioms stage_limits
end PlanSize
end ConcreteF.TriEnergy.Residual.FixedField
