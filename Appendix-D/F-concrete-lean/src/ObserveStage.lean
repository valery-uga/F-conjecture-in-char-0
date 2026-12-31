import ObserveBudget
import ObserveBridge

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
variable {B : ℕ}

theorem stage (big : primeP ≤ B) (hd : nextWidth B ≤ d)
    (hm : m ≤ B) (hn : n ≤ B) (samples : 12 ≤ e*m) (powers : 36*(m:ℝ)^3 ≤ e*(n+1:ℝ))
    (hv : v ∈ sites B) (dir : Direction linear starred B a b c)
    (inside : ∀ i, w i ∈ box linear v d (nextWidth B:ℝ)⁻¹)
    (hp : C p ∈ opSet omegaK B) (hq : C q ∈ opSet omegaK B) (hr : C r ∈ opSet omegaK B)
    (lin : linear = true → p = 0) (chart : small omegaK d g)
    (diff : ∀ h ∈ box linear v (E d-1) ((B:ℝ)⁻¹/2),
      rootNorm T (shift T (translateAt g h) Y - Y) ≤ 2*δ)
    (move : ∀ y, ChartMotion (placeNorm v) (B:ℝ)⁻¹ linear starred y →
      small omegaK (E d) (g*y*g⁻¹) →
      rootNorm T (shift T (g*y*g⁻¹) f - f) ≤ δ) :
    Nonempty (Test T f Y g (poly p q r) (poly a b c) w e δ m n) := by
  have be := E.grows B
  have ed : E (E B) ≤ d :=
    (Nat.le_add_right _ 3).trans ((E.grows _).trans hd)
  have bd := be.trans ((E.grows _).trans ed)
  have dm := depth_price (big.trans bd) (hm.trans bd) (hn.trans bd)
  have le := (width_cost big).2.2.trans ((E.grows _).trans ed)
  have dc := dir.depth
  have strong : Direction linear starred (E B) a b c :=
    ⟨⟨opSet_mono _ be dc.1,opSet_mono _ be dc.2.1,opSet_mono _ be dc.2.2⟩,dir.line,dir.quad,dir.star⟩
  have l := width_price big
  refine prepared_test (big.trans be) ed (hm.trans be) (hn.trans be) samples powers
    (Residual.FixedField.sites_mono be hv) strong inside
    (ground_at big dc.1 v) (ground_at big dc.2.1 v) (ground_at big dc.2.2 v)
    (ground_at big hp v) (ground_at big hq v) (ground_at big hr v) lin l.1 l.2.1 l.2.2
    (opSet_mono _ le (poly_depth hp hq hr)) (opSet_mono _ le (poly_depth dc.1 dc.2.1 dc.2.2))
    chart (fun h hh => diff h (box_mono (by have := dm.2; omega) le_rfl hh))
    (fun y hy hy' => move y hy (hy'.mono dm.1))

#print axioms stage
end ConcreteF.Windows.Observe
