import ChildPlane

/-!
# The outstanding geometric case after the second-plane estimate

This form of the reduction only asks for an estimate on a confined
side of the original placement. The cost of giving a weak certificate
in the child of a regular parent was proved in ChildPlane. The other
inputs are the place assignments with observations and the horizontal
translation supply.
-/
open scoped Classical
open ConcreteF.Final
noncomputable section
namespace ConcreteF.Windows
set_option maxRecDepth 4100
set_option maxHeartbeats 1200000

variable {T : Table Ground} {x y : ℕ} {a : First T x}
namespace Second
variable (b : Second a y)

/-- The remaining small-set bound on the geometric side. The two
timing restrictions are simultaneous, as scheduled_support shows. -/
def SupportBound :=
  ∀ p t, ∃ z : b.BranchLists p t, z.Time ∧ jump 102 z.parentDepth ≤ z.childDepth ∧
    mass T.wt z.sideFailure ≤ localLoss

theorem scheduled_support (early : b.Early)
    (sup : ∀ p t, mass T.wt (b.scheduled early p t).sideFailure ≤ localLoss) :
    b.SupportBound :=
  fun p t => ⟨_,b.scheduled_ready early p t,
    jump_comp (by decide : 102 < 250000) (by decide : 150000 < 250000),sup p t⟩

structure Frontier : Prop where
  supported : b.SupportBound
  middle : ∀ p t, Nonempty (Readings T (plane y) RatFunc.X
    (b.transportMid p t) b.M (late b.clock))
  parent : ∀ p t, Nonempty (Readings T b.originalList (b.side p t)
    (b.transportParent p t) b.A (late b.clock))
  horizontal : b.scales.WindowRays T (probes b.clock) a.tag

variable {b}
theorem Frontier.toRemaining (s : b.Frontier) (core : Core T) : b.Remaining where
  geometry p t := by
    obtain ⟨z,ok,time,loss⟩ := s.supported p t
    exact ⟨z,ok,loss,z.second_estimate core time⟩
  middle := s.middle
  parent := s.parent
  horizontal := s.horizontal

end Second

def Outstanding (T : Table Ground) :=
  ∀ x, Outer x → ∃ a : First T x, ∀ y, Inner a.clock y → ∃ b : Second a y, b.Frontier

theorem Outstanding.finish (h : Outstanding T) (core : Core T) :
    RemainingEstimates T := by
  intro x hx
  obtain ⟨a,t⟩ := h x hx
  refine ⟨a, fun y hy => ?_⟩
  obtain ⟨b,q⟩ := t y hy
  exact ⟨b,q.toRemaining core⟩

theorem positive_of_frontier (h : ∀ T : Table Ground, Core T → Outstanding T) :
    checkProposed = true :=
  positive_of_remaining (fun T c => (h T c).finish c)

#print axioms Second.scheduled_support
#print axioms Second.Frontier.toRemaining
#print axioms positive_of_frontier
end ConcreteF.Windows
