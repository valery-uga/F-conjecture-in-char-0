import LinearTrials

/-! Reduction using only actual pole comparisons with a bounded contraction axis. -/
open scoped Classical
open ConcreteF.Final
noncomputable section
namespace ConcreteF.Windows
set_option maxHeartbeats 1400000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {T : Table Ground} {x y : ℕ} {a : First T x}
namespace Second
variable {b : Second a y}
structure AxisWork (b : Second a y) : Prop where
  time : b.Timing
  middle : ∀ p t, Nonempty (Readings T (plane y) RatFunc.X
    (b.transportMid p t) b.M (late b.clock))
  parent : ∀ p t, Nonempty (Readings T b.originalList (b.side p t)
    (b.transportParent p t) b.A (late b.clock))
  axis : b.AxisEstimate

theorem AxisWork.support (h : b.AxisWork) (core : Core T) : b.Witnesses :=
  ⟨both_branches core h.time,fun p t => (h.middle p t).map (b.midFit p t),
    fun p t => (h.parent p t).map (b.parentFit p t), b.trials_from_axis core h.axis⟩

end Second

structure Initial.AxisWork (core : Core T) (hx : Outer x) (o : Initial.Offer T x) where
  complex : Initial.ComplexOnly o
  congruence : Initial.Movement o
  later : let a := Initial.build o core hx complex congruence
          ∀ y, Inner a.clock y → ∃ b : Second a y, b.AxisWork

def AxisWorkProblem :=
  ∀ (T : Table Ground) (core : Core T) (x : ℕ) (hx : Outer x) (o : Initial.Offer T x),
    Nonempty (Initial.AxisWork core hx o)

theorem positive_of_axis (h : AxisWorkProblem) : checkProposed = true := by
  apply positive_of_witnesses
  intro T core x hx
  obtain ⟨o⟩ := Initial.obtain_offer core hx
  obtain ⟨r⟩ := h T core x hx o
  refine ⟨Initial.build o core hx r.complex r.congruence,?_⟩
  intro y hy
  obtain ⟨b,hb⟩ := r.later y hy
  exact ⟨b,hb.support core⟩

#print axioms positive_of_axis
end ConcreteF.Windows
