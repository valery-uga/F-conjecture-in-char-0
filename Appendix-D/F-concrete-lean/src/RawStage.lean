import FolnerBridgeBranch
import FRPoleStage
import ChartNetStage

/-!
# The concrete geometric alternatives before transport

The only allowed supporting case is actual confinement on the list of
sections needed by the tests at the pole of the ordered triple. The
remaining alternative is a certificate on the earlier plane in its
lifted coordinates. In both cases the child list must give a certificate.
-/
open scoped Classical NumberField
open RationalSections RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.SecondChart ConcreteF.Physical
noncomputable section
namespace ConcreteF.Scales
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
variable (Q : Scales) (T : Table Ground)

def confined (n : ℕ) (a : Q.Draw) (t : TripleIndex) (i : T.Active) :=
  let X := globalPt Q.G zetaO (fun u => (a u).val)
  let y := sec (X t.val.2.1)
  let z := sec (X t.val.2.2)
  ∀ R ∈ opSet omegaK (Q.d+10+n+4), isSection R →
    (T.colors i R = T.colors i y ∨ T.colors i R = T.colors i z) →
    runs y (z-y) R

def caseAt (n : ℕ) (C B' : Finset (RatFunc Ground)) (a : Q.Draw)
    (t : TripleIndex) :=
  Physical.Case T (Q.good a t) C B' (Q.confined T n a t)

def chosen (n : ℕ) (C B' : Finset (RatFunc Ground)) (a : Q.Draw)
    (t : TripleIndex) :=
  Piece T omegaK actionDepth (Q.good a t) C B' (Q.confined T n a t)

theorem chosen_confined (n : ℕ) (C B' : Finset (RatFunc Ground)) (a : Q.Draw)
    (t : TripleIndex) :
    parentConfined T (Q.good a t) (Q.chosen T n C B' a t) (Q.confined T n a t)
      (opSet omegaK (Q.d+10+n+4)) := fun _ _ h => h

/-- The conditions use raw events, without assigning rows by a minimizer
or comparing costs of individual placements. -/
structure Inputs (nets : Q.Nets)
    (early child nextList : Finset (RatFunc Ground))
    (A E M : Q.V → T.Active → Prop) (e : Q.V → ℝ)
    (ξ : Q.V → Ground) (n : ℕ) : Prop where
  obs : Q.Observations T A E e ξ
  safe : ∀ v i, E v i → i.1.val ∈ T.safeOut omegaK actionDepth
  earlyCert : ∀ v i, E v i → Cert early (T.colors i)
  baseMove : BaseMovement T omegaK actionDepth E Q.place nets.baseDepth
  planeMove : PlaneMovement T omegaK actionDepth M Q.place nets.compareDepth nets.old
  probeBudget : Q.PoleRoom n
  offsets : JointOffsets Q.G Q.L Q.G' Q.L' zetaO ξ
  rays : ∀ a t, Q.RayInputs T n ξ a t E
  branches : ∀ a,
    mass T.wt (fun i => Q.odd T a i ∧ ¬∃ t, Q.caseAt T n child nextList a t i) ≤ allowance
  first : ∀ a t, mass T.wt (fun i => Cert (nets.old.image sec) (T.colors i) ∧
    ∃ v, E v (T.back (bt (Q.good a t)) i) ∧ ¬M v i) ≤ 6*allowance
  second : ∀ a t, mass T.wt (fun i => Cert (aUnion nets.planeReps nets.old) (T.colors i) ∧
    ∃ v, E v (T.back (gT (Q.good a t)) i) ∧ ¬A v i) ≤ 6*allowance

namespace Inputs
variable {Q T} {nets : Q.Nets} {early child nextList : Finset (RatFunc Ground)}
    {A E M : Q.V → T.Active → Prop} {e : Q.V → ℝ} {ξ : Q.V → Ground} {n : ℕ}
    (h : Q.Inputs T nets early child nextList A E M e ξ n)

include h in
theorem select :
    Selection Q T (Q.chosen T n child nextList) := by
  intro a
  refine le_trans (mass_mono T.wt_nn ?_) (h.branches a)
  rintro i ⟨odd, safe, fails⟩
  exact ⟨odd,fun ⟨t,s⟩ => fails ⟨t,safe,s⟩⟩

theorem branch_at (a : Q.Draw) (t : TripleIndex) :
    Branch T omegaK actionDepth (Q.good a t) child nextList
      (Q.chosen T n child nextList a t) (Q.confined T n a t) :=
  case_branch T ((Q.ready_pole a t).middle) _ _ _

include h in
def stage (core : Core T) (s : Stages T.wt E (DSlots Q.place nets.baseDepth))
    (st : Staged T s child (nets.old.image sec) nextList (baseList nets.baseReps)) :
    Q.Stage T where
  nets := nets
  A := A
  E := E
  M := M
  errors := e
  offset := ξ
  obs := h.obs
  protectedE := ⟨h.safe,h.obs.anchor⟩
  baseMove := h.baseMove
  planeMove := h.planeMove
  horizontalList := child
  newList := nextList
  stages := s
  stages_spec := st
  piece := Q.chosen T n child nextList
  supported := Q.confined T n
  select := h.select
  branches := branch_at
  comparisons a t :=
    ⟨Q.pole_force core a t (branch_at a t) h.probeBudget h.offsets
      (Q.chosen_confined T n child nextList a t) (h.rays a t), h.first a t, h.second a t⟩

include h in
theorem incompatible (core : Core T) (s : Stages T.wt E (DSlots Q.place nets.baseDepth))
    (st : Staged T s child (nets.old.image sec) nextList (baseList nets.baseReps)) : False :=
  (h.stage core s st).false_of_core core

end Inputs
#print axioms Inputs.branch_at
#print axioms Inputs.stage
#print axioms Inputs.incompatible
end ConcreteF.Scales
