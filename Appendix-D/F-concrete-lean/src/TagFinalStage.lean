import TagListFit

/-! At the two selected widths the chart comparisons require no further input. -/
open scoped Classical NumberField
open NumberField RationalSections RationalSections.Localization RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.Physical ConcreteF.Motions ConcreteF.SecondChart ConcreteF.CRT
open ConcreteF.Windows.Regular (Tags)
open RatFunc (X)
open ExplicitCurve (E P)
noncomputable section
namespace ConcreteF.Windows.Initial
set_option maxHeartbeats 1400000
set_option maxRecDepth 4900
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {T : Table Ground} {x y : ℕ} {o : Offer T x}
  {core : Core T} {hx : Outer x} {ex : ComplexOnly o} {mv : EarlyMovement o}
  {m : Mid (firstAt o core hx ex mv) y} (z : Finishing m)

theorem ready_both (env : Envelope T) (hy : Inner mv.atTime y) :
    Both (z.toSecond hy) := by
  let a := firstAt o core hx ex mv
  let b := z.toSecond hy
  have b0 := a.enough.trans (Inner.early (x:=a.clock) hy)
  have high := (m.big hy).trans ((jump 6).grows _)
  have limit : jump 1200 (late z.atTime) ≤ jump 620000 (o.w 0) :=
    ((jump 1200).mono b.coverRoom).trans (room_for_fresh o mv 1192 (by decide))
  have yp := ((jump 300000).grows y).trans (inner_bound a hy)
  have up : depth 800003 ≤ depth 800010 := budgetAt_le (by decide : 800003 ≤ 800010)
  refine ⟨z.early,?_,?_⟩
  · exact m.tags.right_reading o (by decide) env b0 (yp.trans up) (Finset.Subset.refl _)
      (m.low.trans (z.enters.trans (late_ge _))) z.mid_limit limit hx
      ⟨1,0,by simp [lin]⟩ (opSet_X _ _)
  intro p t
  exact z.tags.right_reading o (by decide) env high ((m.later_bound hy).trans up)
    (z.list_fit hy) (z.low.trans (late_ge _)) z.parent_limit limit hx
    (b.side_linear p t) (opSet_mono _ b.side_fit (b.side_small p t))

#print axioms ready_both
end ConcreteF.Windows.Initial
