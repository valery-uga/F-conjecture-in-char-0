import RawStage
import WindowsData
import ExactTestsRun

/-!
# Two nested intervals inside the prescribed box

This is a reduction to the bounded analytic tasks. The statement
Localized at the bottom is a proof obligation, not an axiom. The
conditional implication to checkProposed proves the finite deduction,
including both selections of stages and both numerical estimates.
-/

open scoped NumberField Classical BigOperators
open NumberField RationalSections RationalSections.Localization
open ConcreteF.Final ConcreteF.Physical ConcreteF.SecondChart ConcreteF.CRT
noncomputable section
namespace ConcreteF.Windows
set_option maxRecDepth 4096
set_option maxHeartbeats 2200000

variable {T : Table Ground} {x y : ℕ} {a : First T x}
namespace Second
variable (b : Second a y)

def casesAt (p : b.scales.Draw) (t : TripleIndex) :=
  b.scales.caseAt T (late b.clock) (plane (out x)) (plane (inside y)) p t

def piece (p : b.scales.Draw) (t : TripleIndex) :=
  b.scales.chosen T (late b.clock) (plane (out x)) (plane (inside y)) p t

def forMiddle (p : b.scales.Draw) (t : TripleIndex) (i : T.Active) :=
  Cert (plane y) (T.colors i) ∧
    ∃ v, a.tag v (T.back (bt (b.scales.good p t)) i) ∧ ¬b.M v i

def forParent (p : b.scales.Draw) (t : TripleIndex) (i : T.Active) :=
  Cert (aUnion b.nets.planeReps (points y)) (T.colors i) ∧
    ∃ v, a.tag v (T.back (gT (b.scales.good p t)) i) ∧ ¬b.A v i

/-- The two geometric alternatives, two place-consistency estimates and
the horizontal translation supply for the specified finite triangles. -/
structure Tests : Prop where
  branches : ∀ p, mass T.wt (fun i => b.placeOdd p i ∧ ¬∃ t, b.casesAt p t i) ≤ allowance
  middle : ∀ p t, mass T.wt (b.forMiddle p t) ≤ 6 * allowance
  parent : ∀ p t, mass T.wt (b.forParent p t) ≤ 6 * allowance
  rays : ∀ ξ, b.full ξ → ∀ p t, b.scales.RayInputs T (late b.clock) ξ p t a.tag

theorem rays_suffice (supply : b.scales.WindowRays T (probes b.clock) a.tag) :
    ∀ ξ, b.full ξ → ∀ p t, b.scales.RayInputs T (late b.clock) ξ p t a.tag :=
  fun _ off => b.scales.rays_of_window b.earlyReady b.later off supply

variable {b}

theorem Tests.comparisons (h : b.Tests) (core : Core T)
    {ξ : a.V → Ground} (off : b.full ξ)
    (p : b.scales.Draw) (t : TripleIndex) :
    Comparisons T (b.scales.good p t) (plane y) (aUnion b.nets.planeReps (points y))
      (b.piece p t) (b.scales.confined T (late b.clock) p t)
      a.tag b.M b.A (fun v i => b.scales.orderPass T ξ v t i p) := by
  refine ⟨?_, h.middle _ _, h.parent _ _⟩
  exact b.scales.pole_force core p t
    (Scales.Inputs.branch_at (child := plane (out x)) (nextList := plane (inside y)) p t)
    b.lateReady off (b.scales.chosen_confined T _ _ _ p t)
    (h.rays ξ off _ _)

theorem Tests.transport (h : b.Tests) (core : Core T)
    (xo : OuterQuiet T x) (yi : InnerQuiet T (slotEvent a.D T.colors) y)
    {ξ : a.V → Ground} (off : b.full ξ)
    (p : b.scales.Draw) (t : TripleIndex) :
    Nonempty (Transports (b.stages xo yi) b.A
      (fun v i => b.scales.orderPass T ξ v t i p) (b.piece p t)) := by
  let _ : ∀ v : b.scales.V, NeZero (a.n v) := a.positive
  have j := (b.observations off).joint core
  have f := j.base_net (P := b.scales.place) (m₀ := b.scales.m)
    rfl rfl b.scales.root_cube b.scales.root_ne b.scales.root_mem
      b.nets.baseOK b.nets.depth p t
  have g := j.plane_net (P := b.scales.place) (m₀ := b.scales.m)
    rfl rfl b.scales.root_cube b.scales.root_ne b.scales.root_mem
      b.nets.planeOK b.nets.depth b.nets.old b.nets.smallList
      b.nets.compareDepth b.nets.sufficient p t
  obtain ⟨data⟩ := data_of_nets b.nets.planeOK b.caller_bound b.first_motion b.earlier f g
  exact ⟨transports (b.scales.ready_pole p t) (protectedE (a := a)) (b.staged xo yi)
    (Scales.Inputs.branch_at (child := plane (out x)) (nextList := plane (inside y)) p t)
    (h.comparisons core off p t) data⟩

theorem Tests.contradiction (h : b.Tests) (core : Core T)
    (xo : OuterQuiet T x) (yi : InnerQuiet T (slotEvent a.D T.colors) y) : False := by
  obtain ⟨ξ,off⟩ := b.available
  have obs := b.observations off
  refine obs.no_cover core (b.stages xo yi) b.piece ?_
    (fun p t => Classical.choice (h.transport core xo yi off p t))
  intro p
  exact (obs.joint core).assigned b.scales.root_cube b.scales.root_ne b.scales.root_mem
    core.tests core.boundary depth_lower (plane (out x)) (plane (inside y)) p
    (b.scales.confined T (late b.clock) p) (h.branches p)

end Second

/-- The remaining finite localization statement. An initial choice is
allowed to depend on the scalar bound x, but must be fixed before the
inner argument y. All tests on the resulting placement list use the
same two choices. No quantitative or geometric conclusion of the
earlier infinite-family theorem supplies this assertion. -/
def Localized (T : Table Ground) :=
  ∀ x, Outer x → ∃ a : First T x, ∀ y, Inner a.clock y → ∃ b : Second a y, b.Tests

theorem incompatible (core : Core T) (supply : Localized T) : False := by
  obtain ⟨x,xr,xo⟩ := choose_outer T core
  obtain ⟨a,f⟩ := supply x xr
  obtain ⟨y,yr,yi⟩ := a.find core
  obtain ⟨b,h⟩ := f y yr
  exact h.contradiction core xo yi

theorem positive_of_localization
    (supply : ∀ T : Table Ground, Core T → Localized T) :
    checkProposed = true := by
  apply checkProposed_iff.mpr
  intro de
  obtain ⟨T,core⟩ := core_of_decomposition de
  exact incompatible core (supply T core)

#print axioms Second.Tests.comparisons
#print axioms Second.Tests.transport
#print axioms Second.Tests.contradiction
#print axioms incompatible
#print axioms positive_of_localization
end ConcreteF.Windows
