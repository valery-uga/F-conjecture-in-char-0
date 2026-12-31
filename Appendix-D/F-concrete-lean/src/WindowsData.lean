import SecondWindow

/-!
# The two choices of accuracy imply every test needed by the upper bound
-/
open scoped NumberField Classical BigOperators
open NumberField RationalSections RationalSections.Localization
open ConcreteF.Final ConcreteF.Physical ConcreteF.SecondChart ConcreteF.CRT
open ExplicitCurve (P E)
noncomputable section
namespace ConcreteF.Windows

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem smaller_congruence {I : Type*} [Fintype I] {p : PrimeOf Ground}
    {n d m : ℕ} {wt : I → ℝ} {χ : I → RatFunc Ground → Fin 4} {e : ℝ}
    (h : CongruenceLaw p n omegaK d wt χ e) (le : m ≤ d) :
    CongruenceLaw p n omegaK m wt χ e := by
  intro x y hx hy bx by' eq
  exact h x y ⟨opSet_mono _ le hx.1,opSet_mono _ le hx.2⟩
    ⟨opSet_mono _ le hy.1,opSet_mono _ le hy.2⟩ bx by' eq

variable {T : Table Ground} {x y : ℕ} {a : First T x}

namespace Second
variable (b : Second a y)

theorem first_motion : BaseMovement T omegaK (late b.clock) a.tag a.p a.n := by
  intro r short bounded close
  exact a.base_motion r (fun v => (short v).mono b.coverRoom) bounded close

theorem protectedE : Protected T omegaK actionDepth a.tag :=
  ⟨a.safe,fun v i h => (a.initial v i h).1⟩

/-- These hypotheses alone give all comparisons of the nine original
labels and of both endpoints in the period estimate. -/
theorem observations {ξ : a.V → Ground}
    (offset : JointOffsets b.scales.G b.scales.L b.scales.G' b.scales.L' zetaO ξ) :
    b.scales.Observations T b.A a.tag b.error ξ := by
  refine ⟨b.disj, a.disj,fun v i h => (a.initial v i h).1,
    b.observe, b.sum, ?_⟩
  apply Scales.pole_shift_from_congruence b.earlyReady offset (e := a.err)
  · exact fun v => smaller_congruence (a.move v) ((probes_le _).trans b.coverRoom)
  exact a.sum.trans (by norm_num [allowance])

theorem caller_bound : b.nets.bound + 9 ≤ late b.clock := late_extra b.clock b.large

theorem reference_agrees : baseList b.nets.baseReps = baseList a.D := rfl

theorem bdd_preimage : b.nets.old = points y := rfl

/-- Selections in the two nested chains are made with the very same
family of reference events as the finite tests. -/
def stages (one : OuterQuiet T x) (two : InnerQuiet T (slotEvent a.D T.colors) y) :
    Stages T.wt a.tag (DSlots b.scales.place b.nets.baseDepth) :=
  a.stages y one two

theorem staged (one : OuterQuiet T x) (two : InnerQuiet T (slotEvent a.D T.colors) y) :
    Staged T (b.stages one two) (plane (out x)) (b.nets.old.image sec) (plane (inside y))
      (baseList b.nets.baseReps) :=
  a.staged y one two

def full (ξ : a.V → Ground) := JointOffsets b.scales.G b.scales.L b.scales.G' b.scales.L' zetaO ξ

theorem available : ∃ ξ, b.full ξ := b.scales.has_offsets

def placeOdd (p : b.scales.Draw) := b.scales.odd T p

/-- This conclusion uses no assumption on geometric branches or their
coverage. -/
theorem missed (core : Core T) {ξ : a.V → Ground} (offset : b.full ξ) :
    ∃ p, mass T.wt (b.placeOdd p) = 4 ∧
      oddScore b.scales.G b.scales.L zetaO (b.scales.assigned T b.A) T.colors p +
        poleScore (b.scales.assigned T a.tag) (b.scales.orderPass T ξ) p < 43/100 :=
  (b.observations offset).uncovered core

end Second

#print axioms Second.observations
#print axioms Second.staged
#print axioms Second.missed
end ConcreteF.Windows
