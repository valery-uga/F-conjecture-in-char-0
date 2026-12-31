import ObliqueLabels

/-!
# Both finite geometric branches and the remaining analytic problem

The bounds on sideFailure, parentFailure, secondFailure and
childFailure all follow from Core and the arithmetic timing conditions.
There is no remaining assumption on the four colors in these branches.
The final conclusion still requires constructing the place data and
the specified translation witnesses.
-/
open scoped Classical
open ConcreteF.Final
noncomputable section
namespace ConcreteF.Windows
set_option maxHeartbeats 1400000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

variable {T : Table Ground} {x y : ℕ} {a : First T x}
namespace Second
variable {b : Second a y} {p : b.scales.Draw} {t : TripleIndex}

theorem BranchLists.supported (z : b.BranchLists p t) (core : Core T)
    (later : jump 102 z.parentDepth ≤ z.childDepth) :
    mass T.wt z.sideFailure ≤ localLoss := by
  obtain ⟨w,err⟩ := correct_fourth core b p t
  exact z.reduce_side core (z.from_color core later w err)

theorem BranchLists.all_bounds (z : b.BranchLists p t) (core : Core T)
    (tm : z.Time) (later : jump 102 z.parentDepth ≤ z.childDepth) : z.Bounds := by
  obtain ⟨one,two⟩ := z.completed core tm
  exact ⟨z.supported core later,one,z.second_estimate core later,two⟩

theorem both_branches (core : Core T) (tm : b.Timing) (p : b.scales.Draw) :
    mass T.wt (fun i => b.placeOdd p i ∧ ¬∃ t, b.casesAt p t i) ≤ allowance := by
  apply b.branches_of_bounds core p
  intro t
  obtain ⟨z,timing,le⟩ := tm p t
  exact ⟨z,z.all_bounds core timing le⟩

theorem early_branches (core : Core T) (early : b.Early) (p : b.scales.Draw) :
    mass T.wt (fun i => b.placeOdd p i ∧ ¬∃ t, b.casesAt p t i) ≤ allowance :=
  both_branches core (timing_of_early early) p

structure Analytic (b : Second a y) : Prop where
  time : b.Timing
  middle : ∀ p t, Nonempty (Readings T (plane y) RatFunc.X
    (b.transportMid p t) b.M (late b.clock))
  parent : ∀ p t, Nonempty (Readings T b.originalList (b.side p t)
    (b.transportParent p t) b.A (late b.clock))
  horizontal : b.scales.WindowRays T (probes b.clock) a.tag

theorem Analytic.data (h : b.Analytic) (core : Core T) : b.Data :=
  ⟨both_branches core h.time,h.middle,h.parent,h.horizontal⟩

end Second

structure Initial.Analytic (core : Core T) (hx : Outer x) (o : Initial.Offer T x) where
  complex : Initial.ComplexOnly o
  congruence : Initial.Movement o
  later : let a := Initial.build o core hx complex congruence
          ∀ y, Inner a.clock y → ∃ b : Second a y, b.Analytic

def AnalyticProblem :=
  ∀ (T : Table Ground) (core : Core T) (x : ℕ) (hx : Outer x) (o : Initial.Offer T x),
    Nonempty (Initial.Analytic core hx o)

theorem positive_of_analytic (h : AnalyticProblem) : checkProposed = true := by
  apply positive_of_data
  intro T core x hx
  obtain ⟨o⟩ := Initial.obtain_offer core hx
  obtain ⟨r⟩ := h T core x hx o
  refine ⟨Initial.build o core hx r.complex r.congruence,?_⟩
  intro y hy
  obtain ⟨b,hb⟩ := r.later y hy
  exact ⟨b,hb.data core⟩

#print axioms Second.BranchLists.supported
#print axioms Second.both_branches
#print axioms Second.early_branches
#print axioms positive_of_analytic
end ConcreteF.Windows
