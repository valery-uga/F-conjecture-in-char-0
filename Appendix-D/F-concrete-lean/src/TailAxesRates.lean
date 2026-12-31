import TailPairReady

/-! Continuation version of TagAxesRates. Only the depth of subsequent requests depends on the tail. -/
open scoped Classical
open ConcreteF.Final ConcreteF.Physical ConcreteF.TriEnergy ConcreteF.Motions
open ConcreteF.TriEnergy.Residual.FixedField
open ConcreteF.TriEnergy.Signed (workPrecision workError)
open ExplicitCurve (H E P Size)
noncomputable section
namespace ConcreteF.Windows.Regular
set_option maxHeartbeats 1050000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
open ConcreteF.Windows
variable (K : ExplicitCurve.Size)
variable {u b : ℕ} {α η : ℝ}

theorem nested_cost_tail (j w : ℕ) :
    H 8 (bothCost (rise K (j+8))) w ≤ rise K (j+11) w := by
  have a : H 0 (rise K (j+8)) ≤ rise K (j+9) := rise_next K (by omega)
  have b : bothCost (rise K (j+8)) ≤ rise K (j+10) :=
    fun n => ((H 0).mono a n).trans (rise_next K (by omega) _)
  exact ((H 8).mono b w).trans (rise_next K (by omega) _)


#print axioms nested_cost_tail
end ConcreteF.Windows.Regular
