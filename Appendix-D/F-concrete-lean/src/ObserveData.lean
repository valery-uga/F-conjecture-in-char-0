import ObserveMotionDepth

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

structure Direction (linear starred : Bool) (x : ℕ) (a b c : Ground) : Prop where
  depth : C a ∈ opSet omegaK x ∧ C b ∈ opSet omegaK x ∧ C c ∈ opSet omegaK x
  line : linear = true → a = 0 ∧ b ≠ 0
  quad : linear = false → a ≠ 0
  star : starred = true → b ≠ 0 ∧ c ≠ 0

def innerWidth (x : ℕ) := E (E x+3)
def basisPrice (x : ℕ) := scalarBound (E x+3)

structure InnerList (linear : Bool) (v : AllPlaces Ground) (x d : ℕ)
    (u y z : A → Ground) : Prop where
  line : linear = true → ∀ i, u i = 0
  depth : ∀ i, C (u i) ∈ opSet omegaK d ∧ C (y i) ∈ opSet omegaK d ∧ C (z i) ∈ opSet omegaK d
  widths : ∀ i, placeNorm v (u i) ≤ (innerWidth x:ℝ)⁻¹ ∧
    placeNorm v (y i) ≤ (innerWidth x:ℝ)⁻¹ ∧ placeNorm v (z i) ≤ (innerWidth x:ℝ)⁻¹

structure Prepared (starred : Bool) (v : AllPlaces Ground) (m x d : ℕ)
    (h : RatFunc Ground) (w : A → RatFunc Ground) where
  b : BasisData h w (Fin m)
  params : ∀ i, C (b.p i) ∈ opSet omegaK (E x)
  shifts : ∀ i, C (b.s i).val ∈ opSet omegaK (E x) ∧ C (b.t i) ∈ opSet omegaK (E x)
  close : ∀ i, placeNorm v ((b.s i).val-1) ≤ (x:ℝ)⁻¹ ∧ placeNorm v (b.t i) ≤ (x:ℝ)⁻¹
  fixed : ∀ i, starred = true → b.t i = 0
  small : b.small (placeNorm v) (third (basisPrice x)*(innerWidth x:ℝ)⁻¹)
  depth : ∀ i, C (b.x i) ∈ opSet omegaK (d+8) ∧ C (b.y i) ∈ opSet omegaK (d+8) ∧
    C (b.z i) ∈ opSet omegaK (d+8)

theorem inverse_cost (big : primeP ≤ x) (ha : C a ∈ opSet omegaK x) :
    placeNorm v a⁻¹ ≤ basisPrice x := by
  refine ground_at (big.trans ((E.grows _).trans (Nat.le_add_right _ _))) ?_ v
  rw [map_inv₀]
  exact opSet_mono _ (Nat.add_le_add (E.grows _) (by decide)) (opSet_inv ha)

theorem twice_depth (ha : C a ∈ opSet omegaK x) : C (2*a) ∈ opSet omegaK (x+1) := by
  rw [two_mul,map_add]
  exact opSet_add ha ha

theorem double_cost (big : primeP ≤ x) (ha : C a ∈ opSet omegaK x) :
    placeNorm v (2*a)⁻¹ ≤ basisPrice x := by
  refine ground_at (big.trans ((E.grows _).trans (Nat.le_add_right _ _))) ?_ v
  rw [map_inv₀]
  exact opSet_mono _ (Nat.add_le_add (E.grows _) (by decide : 2 ≤ 3)) (opSet_inv (twice_depth ha))
end ConcreteF.Windows.Observe
