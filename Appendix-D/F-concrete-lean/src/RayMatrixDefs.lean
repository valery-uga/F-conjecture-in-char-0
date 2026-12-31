import RayMatrixCore
import RayLawDefs

/-!
# Finite one-ray input

All scalar distributions use distinct nonzero supports. The hypotheses
below specify exactly which shifts and dilations are tested. Values of
a test function at zero are allowed even though an untransformed draw
is always nonzero.
-/

open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.RayLaw
noncomputable section
namespace ConcreteF.RayMatrix

variable {k : Type*} [Field k]

def Change (L : Law k) (ε : ℝ) (m : k → k) : Prop :=
  ∀ f : k → ℝ, UnitBound f → |L.avg (fun t => f (m t)) - L.avg f| ≤ ε

def Trans (L : Law k) (ε : ℝ) (s : k) := Change L ε (fun x => x+s)
def Scale (L : Law k) (ε : ℝ) (r : k) := Change L ε (fun x => r*x)

def ratio (s : k) (u v : ℕ) := s/((u:k)-v)
def cellCount (D : ℕ) := (2*D+1)^D
def recordCount (D : ℕ) := cellCount D ^ cellCount D

structure Counts (δ : ℝ) (D M : ℕ) : Prop where
  pos : 0 < δ
  small : δ ≤ 1/8
  dim : 4 ≤ D*δ^2
  many : recordCount D ≤ M

structure Stage (T X H Z : Law k) (δ : ℝ) (M : ℕ) : Prop where
  hx : ∀ x ∈ X.support, Trans H (δ^2) x
  zx : ∀ x ∈ X.support, Trans Z (δ^2) x
  xt : ∀ s ∈ T.support, Trans X (δ^2) s
  xn : ∀ u : ℕ, u ≤ M → Trans X (δ^2) u
  scaled : ∀ s ∈ T.support, ∀ u : ℕ, u ≤ M → ∀ v : ℕ, v ≤ M → u ≠ v →
    let r := ratio s u v
    Scale X (δ^2) r ∧ Scale H (δ^2) r ∧ Scale Z (δ^2) r ∧ Trans X (δ^2) (r*v)

structure Sizes (η δ : ℝ) (D M L m : ℕ) : Prop extends Counts δ D M where
  eta_pos : 0 < η
  eta_small : η ≤ 1/8
  fine : δ ≤ η^10
  length : 1 ≤ L*δ^2
  steps : 1 ≤ m*η^2

structure Tests (T : ℕ → Law k) (H Z R : Law k) (δ : ℝ) (M L : ℕ) : Prop where
  stage : ∀ j < L, Stage (T j) (T (j+1)) H Z δ M
  xr : ∀ j < L, ∀ r ∈ R.support, Scale (T (j+1)) (δ^2) r
  hr : ∀ r ∈ R.support, Scale H (δ^2) r
  zh : ∀ h ∈ H.support, Scale Z (δ^2) h
  atom : ∀ a : k, H.avg (fun h => flag (h=a)) ≤ δ^2

def smoothed (R : Law k) (f : k → ℝ) (w : k) := R.avg (fun r => f (r*w))

def Flat (B R : Law k) (f : k → ℝ) (c δ : ℝ) : Prop :=
  B.avg (fun w => (smoothed R f w - c)^2) ≤ δ^2

def Binary (f : k → ℝ) := ∀ w, f w = 0 ∨ f w = 1

def Allowed (T : ℕ → Law k) (H : Law k) (L : ℕ) (e : k × k) : Prop :=
  (∃ j < L, e.1 ∈ (T (j+1)).support) ∧ e.2-e.1 ∈ H.support ∧ e.2 ≠ 0

def misses (f : k → ℝ) (E : Finset (k × k)) (z : k) :=
  ∀ e ∈ E, f (e.1+(e.2-e.1)*z) = 0

def uncovered (Z : Law k) (f : k → ℝ) (E : Finset (k × k)) :=
  Z.avg (fun z => flag (misses f E z))

end ConcreteF.RayMatrix
