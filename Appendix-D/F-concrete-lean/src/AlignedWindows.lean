import Alignment

/-!
# The two chart comparisons from placewise functions

The position of each reading is fixed by the chosen chart. Its direction
is the image of a horizontal translation in that chart. In this deduction
the inputs to the two place comparisons are positive functions with small
translation defects, together with bounds on the loss in the reading.
-/
open scoped Classical NumberField
open NumberField RationalSections RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.Physical ConcreteF.SecondChart
noncomputable section

namespace ConcreteF.Windows
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
variable {T : Table Ground} {x y : ℕ} {a : First T x}

namespace Second
variable (b : Second a y)

def transportMid (p : b.scales.Draw) (t : TripleIndex) (v : a.V) (i : T.Active) :=
  a.tag v (T.back (bt (b.scales.good p t)) i)

def transportParent (p : b.scales.Draw) (t : TripleIndex) (v : a.V) (i : T.Active) :=
  a.tag v (T.back (gT (b.scales.good p t)) i)

def side (p : b.scales.Draw) (t : TripleIndex) :=
  let X := globalPt b.scales.G zetaO (fun u => (p u).val)
  sec (X t.val.2.2) - sec (X t.val.2.1)

def originalList := aUnion b.nets.planeReps (points y)

theorem original_small : b.originalList ⊆ opSet omegaK (b.nets.bound+5) :=
  aUnion_mem b.nets.planeOK b.nets.smallList

theorem original_linear (z) (hz : z ∈ b.originalList) : isSection z := by
  rw [originalList, ← movedList_labels] at hz
  obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hz
  exact ⟨q.1,q.2,rfl⟩

theorem side_small (p : b.scales.Draw) (t : TripleIndex) :
    b.side p t ∈ opSet omegaK (b.scales.d+8) :=
  opSet_sub (b.scales.global_short p t.val.2.2).sec_mem
    (b.scales.global_short p t.val.2.1).sec_mem

theorem side_linear (p : b.scales.Draw) (t : TripleIndex) :
    isSection (b.side p t) := by
  let X := globalPt b.scales.G zetaO (fun u => (p u).val)
  let Y := X t.val.2.1
  let Z := X t.val.2.2
  refine ⟨Z.1-Y.1,Z.2-Y.2,?_⟩
  simp only [side,sec,lin,map_sub,Y,Z,X]
  ring

theorem side_ne (p : b.scales.Draw) (t : TripleIndex) :
    b.side p t ≠ 0 := sub_ne_zero.mpr (b.scales.good p t).sec_ne.2.2

/-- Here the bounds for the two disagreements are conclusions of
the finite comparison. The observations themselves still have to be built. -/
structure Witnesses : Prop where
  branches : ∀ p, mass T.wt (fun i => b.placeOdd p i ∧ ¬∃ t, b.casesAt p t i) ≤ allowance
  middle : ∀ p t, Nonempty (Alignment T (plane y) RatFunc.X (b.transportMid p t) b.M)
  parent : ∀ p t, Nonempty (Alignment T b.originalList (b.side p t) (b.transportParent p t) b.A)
  rays : ∀ ξ, b.full ξ → ∀ p t, b.scales.RayInputs T (late b.clock) ξ p t a.tag

variable {b}

theorem Witnesses.tests (w : b.Witnesses) (core : Core T) : b.Tests where
  branches := w.branches
  middle p t := (Classical.choice (w.middle p t)).estimate core
  parent p t := (Classical.choice (w.parent p t)).estimate core
  rays := w.rays

end Second

def SupportedLocalization (T : Table Ground) :=
  ∀ x, Outer x → ∃ a : First T x, ∀ y, Inner a.clock y → ∃ b : Second a y, b.Witnesses

theorem SupportedLocalization.localize (h : SupportedLocalization T) (core : Core T) :
    Localized T := by
  intro x hx
  obtain ⟨a,s⟩ := h x hx
  refine ⟨a, fun y hy => ?_⟩
  obtain ⟨b,w⟩ := s y hy
  exact ⟨b,w.tests core⟩

theorem positive_of_witnesses (supply : ∀ T : Table Ground, Core T → SupportedLocalization T) :
    checkProposed = true :=
  positive_of_localization (fun T core => (supply T core).localize core)

#print axioms Second.original_small
#print axioms Second.side_small
#print axioms Second.side_linear
#print axioms Second.Witnesses.tests
#print axioms positive_of_witnesses
end ConcreteF.Windows
