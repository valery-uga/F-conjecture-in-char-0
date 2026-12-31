import LinearCheckPrice

/-! The actual period trials require the last side only on charts with a bounded axis. -/
open scoped Classical NumberField
open RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.Physical ConcreteF.Final.PoleData ConcreteF.Motions
open ExplicitCurve (P E)
noncomputable section
namespace ConcreteF.Windows.Second
set_option maxHeartbeats 1400000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {T : Table Ground} {x y : ℕ} {a : First T x} (b : Second a y)

def AxisEstimate : Prop :=
  ∀ m : Posn Ground, LinearChild.Axis m b.rayStart →
    mass T.wt (LinearChild.last T m x b.rayStart b.rayLast) ≤ LinearChild.loss b.rayStart

theorem axis_room : jump 12 (jump 7 b.rayLast)+3 ≤ late b.clock := by
  have h : jump 12 (jump 7 b.rayLast) ≤ probes b.clock :=
    ((jump 12).mono (jump_comp (by decide : 7 < 50001) (by decide : 50000 < 50001))).trans
      (jump_comp (by decide : 12 < 60000) (by decide : 50001 < 60000))
  exact (Nat.add_le_add_right (h.trans (E.grows _)) 3).trans b.later

theorem axis_depth (v : b.scales.V) :
    shiftDepth b.scales.periodDepth (b.scales.R' v) b.scales.Constants
      b.scales.PoleArguments + 5 + 16 ≤ b.rayStart := by
  have h := (b.cost.sizes v).1.trans b.periods_early
  have g := b.large.trans ((jump 11000).grows _)
  have u := (WordEst.extra g).trans ((P_le_jump 11000 _).trans (jump_twice _ _))
  have z := (Nat.mul_le_mul_right (jump 11000 b.clock)
    (by omega : 2 ≤ 10*jump 11000 b.clock)).trans u
  change _ ≤ jump (11000+1) b.clock
  omega

theorem trials_from_axis (core : Core T) (axis : b.AxisEstimate) :
    ∀ ξ, b.full ξ → ∀ p t, b.scales.RayInputs T (late b.clock) ξ p t a.tag := by
  intro ξ off p t v q
  have hb := pair_bounded (b.scales.for_period_base v) b.scales.for_period_constants
    b.scales.for_period_pole (off v) (t,p) q
  have reg := pair_regular (b.scales.period_ne (t,p)) (off v).choose_spec.2.2.2.1 q
  obtain ⟨m,hm,h0,h1,hX⟩ := LinearChild.chart_for reg hb q.2.2.2 (b.axis_depth v)
  obtain ⟨err,sq,one⟩ := b.period_price v
  have le : x ≤ b.rayStart := a.enters.trans ((first_ge _).trans
    ((b.range.early.trans b.enters).trans ((jump 11001).grows _)))
  have start : jump 125 b.rayStart ≤ b.rayLast :=
    jump_comp (by decide : 125 < 50000) (by decide : 11001 < 50000)
  have paid : late b.clock ≤ actionDepth :=
    b.below.trans (budgetAt_le (by decide : 999993 ≤ 999997))
  have result := LinearChild.horizontal (F := a.tag v) core a.limits.large le hm.short
    hm.linear hm.tangent start b.axis_room paid (fun i hi => (a.initial v i hi).2)
    (axis m hm) err sq one
  rw [h1,hX,h0] at result
  exact result

#print axioms trials_from_axis
end ConcreteF.Windows.Second
