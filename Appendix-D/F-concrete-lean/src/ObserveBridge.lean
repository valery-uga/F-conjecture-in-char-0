import ObserveInside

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

variable {p q r : Ground} {R : ℝ}
open Prepared

theorem prepare_box (big : primeP ≤ x) (hm : m ≤ x) (xd : x ≤ d)
    (hv : v ∈ sites x) (dir : Direction linear starred x a b c)
    (inside : ∀ i, w i ∈ box linear v d (innerWidth x:ℝ)⁻¹) :
    Nonempty (Prepared starred v m x d (poly a b c) w) := by
  choose u y z eq line hu hy hz wu wy wz using fun i => mem_box.mp (inside i)
  have sm : InnerList linear v x d u y z :=
    ⟨fun h i => line i h,fun i => ⟨hu i,hy i,hz i⟩,fun i => ⟨wu i,wy i,wz i⟩⟩
  rw [show w = fun i => poly (u i) (y i) (z i) from funext eq]
  exact prepare big (hm.trans (P.grows _)) xd hv dir sm

theorem prepared_test (big : primeP ≤ x) (hd : E x ≤ d)
    (hm : m ≤ x) (hn : n ≤ x) (samples : 12 ≤ e*m) (powers : 36*(m:ℝ)^3 ≤ e*(n+1:ℝ))
    (hv : v ∈ sites x) (dir : Direction linear starred x a b c)
    (inside : ∀ i, w i ∈ box linear v d (innerWidth x:ℝ)⁻¹)
    (ha : placeNorm v a ≤ M) (hb : placeNorm v b ≤ M) (hc : placeNorm v c ≤ M)
    (hp : placeNorm v p ≤ M) (hq : placeNorm v q ≤ M) (hr : placeNorm v r ≤ M)
    (lin : linear = true → p = 0) (le : (x:ℝ)⁻¹ ≤ ε) (price : 11*(x:ℝ)⁻¹*M ≤ ε)
    (low : (x:ℝ)⁻¹*(6*M) ≤ R)
    (anchor : poly p q r ∈ opSet omegaK d) (direct : poly a b c ∈ opSet omegaK d)
    (chart : small omegaK d g)
    (diff : ∀ h ∈ box linear v (wordCost d m n+5) R,
      rootNorm T (shift T (translateAt g h) Y - Y) ≤ 2*δ)
    (move : ∀ y, ChartMotion (placeNorm v) ε linear starred y →
      small omegaK (testDepth d m n) (g*y*g⁻¹) →
      rootNorm T (shift T (g*y*g⁻¹) f - f) ≤ δ) :
    Nonempty (Test T f Y g (poly p q r) (poly a b c) w e δ m n) := by
  obtain ⟨b0⟩ := prepare_box big hm ((E.grows _).trans hd) hv dir inside
  refine b0.finite_test big hd hm hn samples powers hp hq hr lin le price anchor direct chart ?_ move
  intro i u z norm y _
  have up : E x ≤ wordCost d m n := hd.trans (by unfold wordCost; omega)
  have su := (E.grows x).trans up
  have dx : (x:ℝ)⁻¹ ≤ 1 := LinearChild.top big
  refine diff _ (in_box (near_two _ (b0.close i).1 dx) ((b0.close i).2.trans dx)
    ha hb hc (fun h => (dir.line h).1) ?_ (opSet_mono _ su dir.depth.1)
    (opSet_mono _ su dir.depth.2.1) (opSet_mono _ su dir.depth.2.2)
    (opSet_mono _ up (b0.shifts i).1) (opSet_mono _ up (b0.shifts i).2)
    (b0.delta_small hd i u z))
  exact (mul_le_mul_of_nonneg_right norm (mul_nonneg (by norm_num)
    (((placeNorm v).nonneg _).trans ha))).trans low

#print axioms prepared_test
end ConcreteF.Windows.Observe
