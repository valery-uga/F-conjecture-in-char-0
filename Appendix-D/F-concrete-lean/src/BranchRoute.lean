import DoubleCover

/-!
# A sufficient set of analytical inputs with the two completions removed

The local geometric inputs are the two-ray estimate for singleton colors,
normalization on a supported side, and the passage through the second
plane. The two completions of weak certificates, as well as selection,
reindexing, transport and every union bound over the Hesse triples,
are consequences.
-/
open scoped Classical
open ExplicitCurve (P)
open RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.Physical ConcreteF.Motions ConcreteF.SecondChart
open ConcreteF.MoveVertex (repeats)
noncomputable section
namespace ConcreteF.Windows

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {T : Table Ground} {x y : ℕ} {a : First T x}

namespace Two
variable {m : Posn Ground} {u d : ℕ}

def Request (T : Table Ground) (m : Posn Ground) (u d : ℕ) : Prop :=
  ∃ r t v, Third.Rates u r t ∧ 4*r+repeats r+22 ≤ v ∧ jump 7 v ≤ d ∧ RayInput T m u r v

theorem Request.complete (s : Request T m u d) (core : Core T)
    (hm : small omegaK u m) (paid : d ≤ actionDepth) :
    mass T.wt (fun i => Weak (plane u) (T.colors i ∘ m) ∧
      ¬Cert (plane d) (T.colors i ∘ m)) ≤ localLoss := by
  obtain ⟨_,_,_,a,b,c,h⟩ := s
  exact finish core a hm b c paid h

end Two

namespace Second
variable (b : Second a y)

include a in
theorem outer_paid : out x ≤ actionDepth :=
  (out_next a.limits.2).trans (budgetAt_le (by decide : 800003 ≤ 999997))

include b in
theorem inner_paid : inside y ≤ actionDepth :=
  b.range.2.trans (a.exits.trans (outer_paid (a := a)))

theorem small_chart (p : b.scales.Draw) (t : TripleIndex) :
    small omegaK (b.scales.d+10) (gT (b.scales.good p t)) :=
  small_gT _ (b.scales.global_short p t.val.1)
    (b.scales.global_short p t.val.2.1) (b.scales.global_short p t.val.2.2)

theorem exit_to_weak (p : b.scales.Draw) (t : TripleIndex) (i : T.Active)
    (reg : b.regularSide p t i) : Weak (plane b.lowerPlane) (T.colors i) := by
  have h : Weak (BranchGeometry.board b.scales (late b.clock)) (T.colors i) :=
    ⟨_,_,_,reg.2⟩
  exact h.mono (board_to_plane _ _)

namespace BranchLists
variable {b} {p : b.scales.Draw} {t : TripleIndex} (z : b.BranchLists p t)

structure Inputs : Prop where
  parent : Two.Request T 1 b.lowerPlane z.parentDepth
  child : Two.Request T (gT (b.scales.good p t)) z.childDepth (out x)
  chart : b.scales.d+10 ≤ z.childDepth
  supported : mass T.wt z.sideFailure ≤ localLoss
  second : mass T.wt z.secondFailure ≤ localLoss

theorem parent_bound (core : Core T) (h : z.Inputs) :
    mass T.wt z.parentFailure ≤ localLoss := by
  have room := (Nat.le_add_right _ 7).trans (z.hi.trans b.inner_paid)
  refine le_trans (mass_mono T.wt_nn ?_) (h.parent.complete core (small.one _ _) room)
  exact fun i bad => ⟨b.exit_to_weak p t i bad.2.1,bad.2.2⟩

theorem child_bound (core : Core T) (h : z.Inputs) :
    mass T.wt z.childFailure ≤ localLoss := by
  refine le_trans (mass_mono T.wt_nn ?_) (h.child.complete core
    ((b.small_chart _ _).mono h.chart) (outer_paid (a := a)))
  exact fun _ bad => bad.2.2

theorem bounds (core : Core T) (h : z.Inputs) : z.Bounds :=
  ⟨h.supported,z.parent_bound core h,h.second,z.child_bound core h⟩

end BranchLists

structure LocalInputs : Prop where
  geometry : ∀ p t, ∃ z : b.BranchLists p t, z.Inputs
  middle : ∀ p t, Nonempty (Readings T (plane y) RatFunc.X
    (b.transportMid p t) b.M (late b.clock))
  parent : ∀ p t, Nonempty (Readings T b.originalList (b.side p t)
    (b.transportParent p t) b.A (late b.clock))
  horizontal : b.scales.WindowRays T (probes b.clock) a.tag

variable {b}

theorem LocalInputs.data (w : b.LocalInputs) (core : Core T) : b.Data where
  branches p := b.branches_of_bounds core p fun t => by
    obtain ⟨z,inputs⟩ := w.geometry p t
    exact ⟨z,z.bounds core inputs⟩
  middle := w.middle
  parent := w.parent
  horizontal := w.horizontal

end Second

/-- This sufficient condition has separate inputs for the two geometric
alternatives and for the ray tests. Its construction is still open. -/
def LocalEstimates (T : Table Ground) :=
  ∀ x, Outer x → ∃ a : First T x, ∀ y, Inner a.clock y → ∃ b : Second a y, b.LocalInputs

theorem LocalEstimates.data (h : LocalEstimates T) (core : Core T) : FiniteData T := by
  intro x hx
  obtain ⟨a,f⟩ := h x hx
  refine ⟨a,fun y hy => ?_⟩
  obtain ⟨b,q⟩ := f y hy
  exact ⟨b,q.data core⟩

theorem positive_of_estimates (h : ∀ T : Table Ground, Core T → LocalEstimates T) :
    checkProposed = true := positive_of_data (fun T c => (h T c).data c)

#print axioms Second.BranchLists.parent_bound
#print axioms Second.BranchLists.child_bound
#print axioms Second.LocalInputs.data
#print axioms positive_of_estimates
end ConcreteF.Windows
