import ObserveReady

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
open ConcreteF.TriEnergy
variable {h : RatFunc Ground} {w : A → RatFunc Ground} {n : ℕ}
    {T : Table Ground} {f Y : T.Point → ℝ} {e δ ε M : ℝ} {g : Posn Ground}

namespace Prepared
variable (p : Prepared starred v m x d h w)

def testDepth (d m n : ℕ) := 5*(wordCost d m n+1)+20

theorem finite_test (big : primeP ≤ x) (hd : E x ≤ d)
    (hm : m ≤ x) (hn : n ≤ x) (samples : 12 ≤ e*m) (powers : 36*(m:ℝ)^3 ≤ e*(n+1:ℝ))
    (ha : placeNorm v a ≤ M) (hb : placeNorm v b ≤ M) (hc : placeNorm v c ≤ M)
    (lin : linear = true → a = 0) (le : (x:ℝ)⁻¹ ≤ ε) (price : 11*(x:ℝ)⁻¹*M ≤ ε)
    (anchor : poly a b c ∈ opSet omegaK d) (direct : h ∈ opSet omegaK d)
    (chart : Motions.small omegaK d g)
    (diff : ∀ i (u z : Draw A (Fin m) n), placeNorm v (p.b.delta i u z) ≤ (x:ℝ)⁻¹ →
      let y := translateAt g (C (p.b.delta i u z)*p.b.line i)
      Motions.small omegaK (testDepth d m n) y → rootNorm T (shift T y Y - Y) ≤ 2*δ)
    (move : ∀ y, ChartMotion (placeNorm v) ε linear starred y →
      Motions.small omegaK (testDepth d m n) (g*y*g⁻¹) →
      rootNorm T (shift T (g*y*g⁻¹) f - f) ≤ δ) :
    Nonempty (Test T f Y g (poly a b c) h w e δ m n) := by
  have up : d ≤ wordCost d m n + 1 := by unfold wordCost; omega
  have st (i) := opSet_mono _ (hd.trans up) (p.shifts i).1
  have tr (i) := opSet_mono _ (hd.trans up) (p.shifts i).2
  refine p.test big hm hn samples powers ha hb hc lin le price ?_ ?_
  · intro i u z high
    exact diff i u z high (delta_depth (chart.mono up) (st i) (tr i)
      (opSet_mono _ (Nat.le_succ _) (p.delta_small hd i u z)) (opSet_mono _ up direct))
  intro i u z r eq y hy
  exact move y hy (conjugate_depth (chart.mono up) (st i) (tr i)
    (show C r.val ∈ _ by rw [eq]; exact p.scalar_small hd i u z) (opSet_mono _ up anchor))

#print axioms finite_test
end Prepared
end ConcreteF.Windows.Observe
