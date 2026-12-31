import ChildSamples

/-! # Child off-side markers and the two return budgets -/
open scoped Classical
open ExplicitCurve
open ConcreteF.Child
noncomputable section
namespace ConcreteF.ChildSide

def Mark (χ : RatFunc Ground → Fin 4) (m : Posn Ground) (D : ℕ) (B : Fin 4) :=
  ∃ s : Ground, s ≠ 0 ∧ RatFunc.C s ∈ opSet omegaK D ∧
    χ (m (RatFunc.X + RatFunc.C s)) = B

def tau (δ : ℝ) := (δ^3/2^16)/4
def beta (δ b : ℝ) := δ/(2*(reps δ b:ℝ)^2)
def eta (δ b : ℝ) := rate (beta δ b) (JointWindow.level (beta δ b) (tau δ))
def needed (δ b : ℝ) := JointWindow.input (beta δ b) (tau δ) (eta δ b)
def count (δ b : ℝ) := reps (beta δ b) (JointWindow.level (beta δ b) (tau δ))
def length (δ b : ℝ) := JointWindow.steps (beta δ b) (tau δ) (eta δ b)
def K := cat E (cat E E)
def depth (A p u : ℕ) := E (E (H 1 K A)) + E p + u + 10

end ConcreteF.ChildSide
