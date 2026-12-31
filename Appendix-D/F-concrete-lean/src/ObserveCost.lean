import ObserveUnits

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

def capCost (x : ℕ) := (1 + 2*scalarBound (x+3))*scalarBound (x+3)

theorem bound_cost (big : primeP ≤ x) (v : AllPlaces Ground)
    (ha : C a ∈ opSet omegaK x) (hb : C b ∈ opSet omegaK x) (hc : C c ∈ opSet omegaK x) :
    cost (placeNorm v) a b c ≤ capCost x := by
  have hi := big.trans (Nat.le_add_right x 3)
  have plus := opSet_add hb hc
  have mul := opSet_mul hb hc
  have den := opSet_inv (opSet_mul (opSet_sub ha hb) (opSet_sub ha hc))
  have s := ground_at hi (z:=b+c) (by rw [map_add]; exact opSet_mono _ (by omega) plus) v
  have t := ground_at hi (z:=b*c) (by rw [map_mul]; exact opSet_mono _ (by omega) mul) v
  have d := ground_at hi (z:=((a-b)*(a-c))⁻¹) (by rw [map_inv₀,map_mul,map_sub,map_sub]; exact den) v
  unfold cost capCost
  push_cast
  exact mul_le_mul (by linarith only [s,t]) d ((placeNorm v).nonneg _) (by positivity)

#print axioms bound_cost
end ConcreteF.Windows.Observe
