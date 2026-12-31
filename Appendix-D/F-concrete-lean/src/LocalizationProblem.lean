import InitialTags
import SupportSeed

/-!
# Remaining estimates with the original place construction exposed

The first family of functions, the 2^(-40) input allowance and its
finite prime indices are all available in the actual outer interval.
To assemble First one still needs complex-place exclusion and uniform
movement of the selected tags. In the second chart the unresolved
supported case can assume two copies of each endpoint color and two
off-line representatives of the third color.
-/
open scoped Classical
open ConcreteF.Final
noncomputable section
namespace ConcreteF.Windows
set_option maxHeartbeats 1350000
set_option maxRecDepth 5000

variable {T : Table Ground} {x y : ℕ} {a : First T x}

namespace Second
variable {b : Second a y} {p : b.scales.Draw} {t : TripleIndex}

theorem BranchLists.reduce_side (z : b.BranchLists p t) (core : Core T)
    (cost : mass T.wt (fun i => b.enriched p t i ∧ z.sideFailure i) ≤ localLoss/2) :
    mass T.wt z.sideFailure ≤ localLoss := by
  have e := (b.twice_each core p t).trans b.copies_cost
  refine le_trans (mass_mono T.wt_nn ?_) ((mass_or T.wt_nn e cost).trans_eq (by ring))
  intro i hi
  by_cases copy : b.enriched p t i
  · exact .inr ⟨copy,hi⟩
  exact .inl ⟨hi.2.1,copy⟩

/-- Only the enriched rows enter the outstanding geometric estimate. -/
structure Tasks (b : Second a y) : Prop where
  support : ∀ p t, ∃ z : b.BranchLists p t, z.Time ∧ jump 102 z.parentDepth ≤ z.childDepth ∧
    mass T.wt (fun i => b.enriched p t i ∧ z.sideFailure i) ≤ localLoss/2
  middle : ∀ p t, Nonempty (Readings T (plane y) RatFunc.X
    (b.transportMid p t) b.M (late b.clock))
  parent : ∀ p t, Nonempty (Readings T b.originalList (b.side p t)
    (b.transportParent p t) b.A (late b.clock))
  horizontal : b.scales.WindowRays T (probes b.clock) a.tag

theorem Tasks.frontier (h : b.Tasks) (core : Core T) : b.Frontier where
  supported p t := by
    obtain ⟨z,time,large,e⟩ := h.support p t
    exact ⟨z,time,large,z.reduce_side core e⟩
  middle := h.middle
  parent := h.parent
  horizontal := h.horizontal

end Second

namespace Initial

/-- These three premises deliberately have no default values. They
must be proved for the family of theorems below to settle the sign. -/
structure Unresolved (core : Core T) (hx : Outer x) (o : Offer T x) where
  complex : ComplexOnly o
  congruence : Movement o
  later : let a := build o core hx complex congruence
          ∀ y, Inner a.clock y → ∃ b : Second a y, b.Tasks

theorem reduce (core : Core T) (hx : Outer x) (o : Offer T x) (h : Unresolved core hx o) :
    ∃ a : First T x, ∀ y, Inner a.clock y → ∃ b : Second a y, b.Frontier := by
  refine ⟨build o core hx h.complex h.congruence,fun y hy => ?_⟩
  obtain ⟨b,f⟩ := h.later y hy
  exact ⟨b,f.frontier core⟩

end Initial

/-- A sufficient finite proof target. This is a proposition and has
not been added to the Lean environment as an axiom. -/
def LocalizationProblem :=
  ∀ (T : Table Ground) (core : Core T) (x : ℕ) (h : Outer x) (o : Initial.Offer T x),
    Nonempty (Initial.Unresolved core h o)

theorem positive_of_problem (h : LocalizationProblem) : checkProposed = true := by
  apply positive_of_frontier
  intro T core x hx
  obtain ⟨o⟩ := Initial.obtain_offer core hx
  exact Initial.reduce core hx o (Classical.choice (h T core x hx o))

#print axioms Second.BranchLists.reduce_side
#print axioms Initial.reduce
#print axioms positive_of_problem
end ConcreteF.Windows
