import PencilAll
import ResidualEarly

/-!
# Pricing the pencil before choosing a later chart

Both applications of the two-center operation have numerical costs
determined by the loss and drift, independent of the selected window.
We bound the reciprocal of its final width at the next E step.
-/
open scoped Classical
open ExplicitCurve
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.CRT
open ConcreteF.TriEnergy.Residual.FixedField
open ConcreteF.JointWindow (input steps level)
noncomputable section
namespace ConcreteF.Pencil
set_option maxHeartbeats 1050000
set_option maxRecDepth 5000
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {u x A : ℕ} {α η : ℝ}

def firstSteps (α η : ℝ) :=
  steps (charge α) (firstLevel α) (secondRate (charge α) (firstLevel α) η)

def nextSteps (α η : ℝ) := steps (charge α) (level (charge α) (firstLevel α)) (η/3)

def widthDenom (u x : ℕ) (α η : ℝ) : ℕ :=
  (scalarBound (u+4+5)+1)*(4*2^nextSteps α η*(4*2^firstSteps α η*(10*x^6)))

theorem denom_le (big : primeP ≤ u+4) (lo : u+9 ≤ x)
    (p : firstSteps α η ≤ x) (q : nextSteps α η ≤ x) :
    widthDenom u x α η ≤ E x := by
  have n := Windows.Price.large (big.trans ((show u+4 ≤ u+9 by omega).trans lo))
  have base : 2 ≤ x := by omega
  have w (i : ℕ) (hi : i ≤ x) := Within.start base hi
  have two := w 2 base
  have four := w 4 (by omega)
  have a := scalarWithin (big.trans (Nat.le_add_right _ 5)) lo
  have b := (w 10 (by omega)).mul ((w x le_rfl).pow (w 6 (by omega)))
  have c := (four.mul (two.pow (w _ p))).mul b
  have d := (four.mul (two.pow (w _ q))).mul c
  exact ((a.add (w 1 (by omega))).mul d).pay (by omega)

theorem width_formula (u x : ℕ) (α η : ℝ) :
    ((widthDenom u x α η:ℕ):ℝ)⁻¹ = pencilWidth u x α η := by
  unfold widthDenom pencilWidth finalWidth TriEnergy.Pencil.shrink lastWidth middleWidth
  unfold JointWindow.shrink JointWindow.inner firstSteps nextSteps TriEnergy.Residual.FixedField.width
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,mul_inv,
    div_eq_mul_inv]
  ring

theorem width_paid (big : primeP ≤ u+4) (lo : u+9 ≤ x)
    (p : firstSteps α η ≤ x) (q : nextSteps α η ≤ x) :
    (E x:ℝ)⁻¹ ≤ pencilWidth u x α η := by
  have sx : 0 < x := by omega
  have pos : 0 < widthDenom u x α η := by unfold widthDenom; positivity
  exact (inv_anti₀ (Nat.cast_pos.mpr pos) (Nat.cast_le.mpr
    (denom_le big lo p q))).trans_eq (width_formula u x α η)

theorem twice_size (K : Size) (i x : ℕ) :
    H i K (H i K x) ≤ H (i+1) K x := by
  have k := two_le_count x
  exact (repeat_size (H i K) (H i K) (srefl _) k (le_refl x)).trans
    (((H i).pays (H i K) x).trans (repeat_level (H i) (srefl K) k x))

theorem E_size (K : Size) (i x : ℕ) : E x ≤ H i K x :=
  (Budget.E_le_level _ _).trans ((H i).mono (show ExplicitCurve.identity ≤ K from K.grows) _)

theorem late_price (K : Size) (x : ℕ) :
    H 2 K (E x) ≤ H 3 K x :=
  ((H 2 K).mono (E_size K _ _)).trans (twice_size K 2 _)

theorem spend (K : Size) (big : primeP ≤ x) (l : firstSteps α η ≤ x) (r : nextSteps α η ≤ x) :
    pencilCost α η (H 2 K (E x)) ≤ H 4 K x := by
  have hx := Windows.Price.large big
  have xs := (H 3 K).grows x
  have hi := late_price K x
  have bound : pencilCost α η (H 2 K (E x)) ≤ 10*(H 3 K x)*(H 3 K x) := by
    change H 2 K (E x)+2+3*nextSteps α η+3*firstSteps α η ≤ _
    have p := Nat.mul_le_mul_right (H 3 K x) (hx.trans xs)
    rw [mul_assoc]
    omega
  exact bound.trans ((WordEst.extra (by omega)).trans
    ((Budget.ground_le_E _).trans ((E_size K 3 _).trans (twice_size K 3 x))))

theorem priced (K : Size) (big : primeP ≤ A) (ua : u+9 ≤ A) :
    H 4 (H 4 K) A + 3*u + 30 ≤ H 6 K A := by
  have p : H 4 (H 4 K) A ≤ H 5 K A :=
    repeat_level (H 4) (srefl K) (two_le_count A) A
  have l := (H 5 K).grows A
  have b := Windows.Price.large big
  have up := RayStage.fit (show 100 ≤ H 5 K A by omega)
  exact (show H 4 (H 4 K) A+3*u+30 ≤ 4*(H 5 K A)+40 by omega).trans
    (up.trans ((Budget.ground_le_E _).trans
      ((E_size K 5 _).trans (twice_size K 5 _))))

#print axioms width_paid
#print axioms spend
#print axioms priced
end ConcreteF.Pencil
