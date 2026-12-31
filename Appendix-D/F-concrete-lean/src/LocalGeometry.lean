import RayComplete

/-!
# Both certificate completions at the required geometric windows

There are two geometric estimates left at this point. On a confined
side one needs the color of the fourth point and the three off-side
witnesses in the normalized chart. In the regular case one needs the
off-side witnesses in that chart once the parent is regular. The
two-ray estimates and the passage to nine points in each chart are
proved from the finite table.
-/
open scoped Classical
open ExplicitCurve (P)
open ConcreteF.Final ConcreteF.Physical ConcreteF.Motions ConcreteF.SecondChart
noncomputable section
namespace ConcreteF.Windows
set_option maxHeartbeats 1150000
set_option maxRecDepth 4096

variable {T : Table Ground} {x y : ℕ} {a : First T x}

namespace Second
variable {b : Second a y} {p : b.scales.Draw} {t : TripleIndex}
namespace BranchLists

variable (z : b.BranchLists p t)

structure Time : Prop where
  parent : jump 29 b.lowerPlane ≤ z.parentDepth
  beginChild : b.scales.d+10 ≤ z.childDepth
  child : jump 29 z.childDepth ≤ out x

structure Alternatives : Prop where
  time : z.Time
  supported : mass T.wt z.sideFailure ≤ localLoss
  second : mass T.wt z.secondFailure ≤ localLoss

theorem inputs (core : Core T) (h : z.Alternatives) : z.Inputs where
  parent := Two.request core (b.board_large.trans (Nat.le_add_right _ _))
    (small.one _ _) h.time.parent
    ((Nat.le_add_right _ 7).trans (z.hi.trans b.inner_paid))
  child := Two.request core
    (b.scales.big.trans ((Nat.le_add_right _ _).trans h.time.beginChild))
    ((b.small_chart p t).mono h.time.beginChild) h.time.child (outer_paid (a := a))
  chart := h.time.beginChild
  supported := h.supported
  second := h.second

theorem completed (core : Core T) (h : z.Time) :
    mass T.wt z.parentFailure ≤ localLoss ∧ mass T.wt z.childFailure ≤ localLoss := by
  constructor
  · refine le_trans (mass_mono T.wt_nn ?_) (Two.complete_original core
      (b.board_large.trans (Nat.le_add_right _ 5)) h.parent
      ((Nat.le_add_right _ 7).trans (z.hi.trans b.inner_paid)))
    exact fun i bad => ⟨b.exit_to_weak p t i bad.2.1,bad.2.2⟩
  refine le_trans (mass_mono T.wt_nn ?_) (Two.complete core
    (b.scales.big.trans ((Nat.le_add_right _ _).trans h.beginChild))
    ((b.small_chart p t).mono h.beginChild) h.child (outer_paid (a := a)))
  exact fun _ bad => bad.2.2

end BranchLists

variable (b)

/-- An explicit choice illustrating that both time inequalities can
be satisfied at once, with ample room for intermediate stages. -/
def Early := b.clock ≤ jump 100000 y

include b in
theorem y_large : 100 ≤ y := a.large.trans b.range.early

theorem lower_control (h : b.Early) : b.lowerPlane ≤ jump 100002 y := by
  have early : late b.clock ≤ jump 100001 y :=
    ((jump 70000).mono h).trans (jump_comp (by decide) (by decide))
  have cap := (P.mono early).trans ((P_le_jump 100001 _).trans (jump_twice _ _))
  exact (Nat.le_add_right _ 7).trans (b.board_budget.trans cap)

include b in
theorem upper_parent : jump 150000 y + 7 ≤ inside y :=
  (Nat.add_le_add (le_refl _) (by decide : 7 ≤ 9)).trans
    (RayStage.prep (y_large (b := b)) (by decide : 150000 < 300000))

include b in
theorem upper_child : jump 29 (jump 250000 y) ≤ out x :=
  (jump_comp (by decide : 29 < 300000) (by decide : 250000 < 300000)).trans
    (b.range.2.trans a.exits)

def scheduled (h : b.Early) (p : b.scales.Draw) (t : TripleIndex) : b.BranchLists p t where
  parentDepth := jump 150000 y
  childDepth := jump 250000 y
  lo := (b.lower_control h).trans (jump_order (by decide) _)
  hi := b.upper_parent
  childRoom := ((jump 29).grows _).trans b.upper_child

theorem scheduled_ready (h : b.Early) (p : b.scales.Draw) (t : TripleIndex) :
    (b.scheduled h p t).Time := by
  refine ⟨?_,?_, b.upper_child⟩
  · exact ((jump 29).mono (b.lower_control h)).trans
      (jump_comp (by decide : 29 < 150000) (by decide : 100002 < 150000))
  · have old : b.scales.d+10 ≤ b.lowerPlane := by
      unfold lowerPlane boardDepth BranchGeometry.depthOf
      omega
    exact old.trans ((b.lower_control h).trans (jump_order (by decide : 100002 ≤ 250000) _))

/-- Inputs still required at a pair of chosen stages. The horizontal
window here is a translation witness for an arbitrary requested pole
triangle. It is distinct from the proved scalar two-ray estimate. -/
structure Remaining : Prop where
  geometry : ∀ p t, ∃ z : b.BranchLists p t, z.Alternatives
  middle : ∀ p t, Nonempty (Readings T (plane y) RatFunc.X
    (b.transportMid p t) b.M (late b.clock))
  parent : ∀ p t, Nonempty (Readings T b.originalList (b.side p t)
    (b.transportParent p t) b.A (late b.clock))
  horizontal : b.scales.WindowRays T (probes b.clock) a.tag

variable {b}
theorem Remaining.inputs (r : b.Remaining) (core : Core T) : b.LocalInputs where
  geometry p t := by
    obtain ⟨z,hz⟩ := r.geometry p t
    exact ⟨z,z.inputs core hz⟩
  middle := r.middle
  parent := r.parent
  horizontal := r.horizontal

end Second

def RemainingEstimates (T : Table Ground) :=
  ∀ x, Outer x → ∃ a : First T x, ∀ y, Inner a.clock y → ∃ b : Second a y, b.Remaining

theorem RemainingEstimates.local (h : RemainingEstimates T) (core : Core T) :
    LocalEstimates T := by
  intro x hx
  obtain ⟨a,f⟩ := h x hx
  refine ⟨a,fun y hy => ?_⟩
  obtain ⟨b,r⟩ := f y hy
  exact ⟨b,r.inputs core⟩

theorem positive_of_remaining (h : ∀ T : Table Ground, Core T → RemainingEstimates T) :
    checkProposed = true := positive_of_estimates (fun T c => (h T c).local c)

#print axioms Second.BranchLists.completed
#print axioms Second.scheduled_ready
#print axioms Second.Remaining.inputs
#print axioms positive_of_remaining
end ConcreteF.Windows
