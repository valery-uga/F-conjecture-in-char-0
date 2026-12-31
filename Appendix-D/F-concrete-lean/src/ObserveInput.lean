import ObserveData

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
variable {m d : ℕ} {A : Type} {v : AllPlaces Ground} {s : ℕ}
    {u y z : A → Ground} {linear starred : Bool}

open ConcreteF.TriEnergy.Residual.FixedField (sites)

theorem direct_cost (big : primeP ≤ x) (ha : C a ∈ opSet omegaK x) :
    placeNorm v a ≤ basisPrice x :=
  ground_at (big.trans ((E.grows x).trans (Nat.le_add_right _ 3)))
    (opSet_mono _ ((E.grows _).trans (Nat.le_add_right _ _)) ha) v

theorem ratio_depth {l : ℕ} {p q : Ground} (le : l ≤ d) (hp : C p ∈ opSet omegaK d)
    (hq : C q ∈ opSet omegaK l) : C (p/q) ∈ opSet omegaK (d+1) := by
  rw [map_div₀]
  exact opSet_div hp (opSet_mono _ le hq)

theorem next_coord {l : ℕ} {p q t : Ground} (le : l ≤ d+3)
    (hp : C p ∈ opSet omegaK d) (hq : C q ∈ opSet omegaK (d+1))
    (ht : C t ∈ opSet omegaK d) (ha : C a ∈ opSet omegaK l) :
    C ((p-q*t)/a) ∈ opSet omegaK (d+4) := by
  apply ratio_depth le _ ha
  rw [map_sub,map_mul]
  exact opSet_sub (opSet_mono _ (by omega) hp)
    (opSet_mul hq (opSet_mono _ (by omega) ht))

theorem last_coord {p q t : Ground}
    (hp : C p ∈ opSet omegaK d) (hq : C q ∈ opSet omegaK (d+1))
    (ht : C t ∈ opSet omegaK (d+4)) (ha : C a ∈ opSet omegaK d)
    (hb : C b ∈ opSet omegaK d) (hc : C c ∈ opSet omegaK d) :
    C ((p-q*c-t*b)/a) ∈ opSet omegaK (d+7) := by
  apply ratio_depth (by omega) _ ha
  simp only [map_sub,map_mul]
  have left := opSet_sub (opSet_mono _ (Nat.le_add_right d 2) hp)
    (opSet_mul hq (opSet_mono _ (Nat.le_succ _) hc))
  exact opSet_sub (opSet_mono _ (by omega) left)
    (opSet_mul ht (opSet_mono _ (by omega) hb))

#print axioms last_coord
end ConcreteF.Windows.Observe
