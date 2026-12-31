import ObserveSmall

/-! A uniform bound for the three interpolation coefficients at all places. -/
open scoped Classical
open ConcreteF.CRT ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy.Signed
open RationalSections RationalSections.LabelHeight
open RationalSections.Localization (AllPlaces placeNorm)
open RatFunc (C)
open ExplicitCurve (P E)
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {x : ℕ} {a b c : Ground}

def tripleCost (L : ℕ) := (1+L*L+(1+L*L)*L*L)*L

theorem triple_real (L : ℕ) : (tripleCost L : ℝ) = third L := by
  simp only [tripleCost,third,second,Nat.cast_mul,Nat.cast_add,Nat.cast_one]

variable {m n t : ℕ}

def scaleCost (x m n t : ℕ) := 2*m^2*n*capCost x*tripleCost (scalarBound (x+3))*t

theorem scale_paid (big : primeP ≤ x) (hm : m ≤ x) (hn : n ≤ x) (ht : t ≤ x) :
    scaleCost x m n t ≤ E (x+3) := by
  have hi := Regular.p100 big
  have low : 2 ≤ x+3 := by omega
  have within := Within.start low (le_refl _)
  have one := within.weaken (by omega : 1 ≤ x+3)
  have two := within.weaken low
  have s := scalarWithin (big.trans (Nat.le_add_right x 3)) le_rfl
  have first := (one.add (two.mul s)).mul s
  have sec := one.add (s.mul s)
  have coord := (sec.add ((sec.mul s).mul s)).mul s
  have cnt := (two.mul ((within.weaken (hm.trans (Nat.le_add_right _ _))).pow two)).mul
    (within.weaken (hn.trans (Nat.le_add_right _ _)))
  exact (((cnt.mul first).mul coord).mul
    (within.weaken (ht.trans (Nat.le_add_right _ _)))).pay (by omega)

theorem scale_price (big : primeP ≤ x) (hm : m ≤ x) (hn : n ≤ x) (ht : t ≤ x) (pos : 0 < t) :
    2 * (m:ℝ)^2 * n * ((capCost x:ℝ) *
      (third (scalarBound (x+3)) * (E (x+3):ℝ)⁻¹)) ≤ (t:ℝ)⁻¹ := by
  have ep := pos.trans_le (ht.trans ((Nat.le_add_right _ 3).trans (E.grows _)))
  have b := scale_paid big hm hn ht
  rw [←triple_real]
  simp only [←mul_assoc]
  rw [←div_eq_mul_inv,←one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast b

#print axioms scale_price
end ConcreteF.Windows.Observe
