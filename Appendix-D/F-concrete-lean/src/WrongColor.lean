import PoleSupport

/-!
# A single remaining geometric error on confined rows

For a chosen line witness and a fixed placement the only new
estimate required is for an incorrect color at the quadratic mark.
No child failure is included in this event. The comparison of charts
still needs the separate estimates listed below.
-/
open scoped Classical
open ConcreteF.Final ConcreteF.SecondChart ConcreteF.BranchGeometry
open ConcreteF.TriEnergy (row)
noncomputable section
namespace ConcreteF.Windows
set_option maxHeartbeats 1250000
set_option maxRecDepth 4600
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

variable {T : Table Ground} {x y : ℕ} {a : First T x}

namespace Second
variable {b : Second a y} {p : b.scales.Draw} {t : TripleIndex}

def Wrong (w : b.LineTest p t) (i : T.Active) :=
  b.placeOdd p i ∧ b.fromSide p t i ∧ b.enriched p t i ∧
  Support.level b.clock ≤ w.f (row T T.core i) ∧
  T.colors i ((gT (b.scales.good p t)) RatFunc.X) ≠ T.colors i (label b.scales p t.val.1)

def ColorEstimate (b : Second a y) :=
  ∀ p t, ∃ w : b.LineTest p t, mass T.wt (Wrong w) ≤ localLoss/8

theorem BranchLists.from_color (z : b.BranchLists p t) (core : Core T)
    (later : jump 102 z.parentDepth ≤ z.childDepth)
    (w : b.LineTest p t) (err : mass T.wt (Wrong w) ≤ localLoss/8) :
    mass T.wt (fun i => b.enriched p t i ∧ z.sideFailure i) ≤ localLoss/2 := by
  have reach : b.boardDepth ≤ z.childDepth :=
    (Nat.le_add_right _ 5).trans (z.lo.trans (((jump 102).grows _).trans later))
  have good := b.confined_child p t core reach
  apply LineTest.reduce z w
  refine (mass_mono T.wt_nn ?_).trans ((mass_or T.wt_nn err good).trans_eq (by ring))
  rintro i ⟨copy,⟨odd,side,fail⟩,level⟩
  by_cases eq : T.colors i ((gT (b.scales.good p t)) RatFunc.X) =
      T.colors i (label b.scales p t.val.1)
  · rw [gT_X] at eq
    have ord : ordered b.scales T p t i := ⟨b.scales.good p t,side.1,eq⟩
    exact .inr ⟨odd,side,copy,ord,fun ok => fail ⟨ord,ok⟩⟩
  exact .inl ⟨odd,side,copy,level,eq⟩

def Timing (b : Second a y) :=
  ∀ p t, ∃ z : b.BranchLists p t, z.Time ∧ jump 102 z.parentDepth ≤ z.childDepth

theorem timing_of_early (h : b.Early) : b.Timing :=
  fun p t => ⟨b.scheduled h p t,b.scheduled_ready h p t,
    jump_comp (by decide : 102 < 250000) (by decide : 150000 < 250000)⟩

structure Work (b : Second a y) : Prop where
  time : b.Timing
  color : b.ColorEstimate
  middle : ∀ p t, Nonempty (Readings T (plane y) RatFunc.X
    (b.transportMid p t) b.M (late b.clock))
  parent : ∀ p t, Nonempty (Readings T b.originalList (b.side p t)
    (b.transportParent p t) b.A (late b.clock))
  horizontal : b.scales.WindowRays T (probes b.clock) a.tag

theorem Work.tasks (h : b.Work) (core : Core T) : b.Tasks where
  support p t := by
    obtain ⟨z,tm,later⟩ := h.time p t
    obtain ⟨w,l⟩ := h.color p t
    exact ⟨z,tm,later,z.from_color core later w l⟩
  middle := h.middle
  parent := h.parent
  horizontal := h.horizontal

end Second

structure Initial.Work (core : Core T) (hx : Outer x) (o : Initial.Offer T x) where
  complex : Initial.ComplexOnly o
  congruence : Initial.Movement o
  later : let a := Initial.build o core hx complex congruence
          ∀ y, Inner a.clock y → ∃ b : Second a y, b.Work

def WorkRemaining :=
  ∀ (T : Table Ground) (core : Core T) (x : ℕ) (hx : Outer x) (o : Initial.Offer T x),
    Nonempty (Initial.Work core hx o)

theorem positive_of_work (h : WorkRemaining) : checkProposed = true := by
  apply positive_of_problem
  intro T core x hx o
  obtain ⟨a⟩ := h T core x hx o
  refine ⟨⟨a.complex,a.congruence,?_⟩⟩
  intro _ y hy
  obtain ⟨b,hb⟩ := a.later y hy
  exact ⟨b,hb.tasks core⟩

#print axioms Second.BranchLists.from_color
#print axioms positive_of_work
end ConcreteF.Windows
