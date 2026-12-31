import Observation
import FolnerBridgeJoint

/-!
# Final contradiction, at a fixed stage of the actual table

This file states the remaining geometric and analytic conditions with
concrete labels, matrices, place depths and probabilities. They do not
include the desired lower or upper estimate on the placements.
-/

open scoped NumberField Classical
open NumberField RationalSections RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.SecondChart ConcreteF.Physical
noncomputable section
namespace ConcreteF.Scales
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable (Q : Scales) (T : Table Ground)

/-- Two earlier resolutions at which the base and plane maps are compared.
The depth for the plane net accommodates the denominators of the earlier
certificate labels. -/
structure Nets where
  baseDepth : Q.V → ℕ
  planeDepth : Q.V → ℕ
  compareDepth : Q.V → ℕ
  posBase : ∀ v, NeZero (baseDepth v)
  posPlane : ∀ v, NeZero (planeDepth v)
  baseReps : NetLifts Q.place baseDepth
  planeReps : NetLifts Q.place planeDepth
  bound : ℕ
  baseOK : NetReady baseReps omegaK bound
  planeOK : NetReady planeReps omegaK bound
  depth : Q.d + 5 ≤ bound
  room : bound + 9 ≤ actionDepth
  old : Finset (Pt Ground)
  smallList : ∀ r ∈ old, Bdd omegaK bound r
  sufficient : ∀ v, compareDepth v + extra (Q.place v) old ≤ planeDepth v

attribute [instance] Nets.posBase Nets.posPlane

theorem enough15 : opSet omegaK (Q.d+15) ⊆ opSet omegaK actionDepth :=
  opSet_mono _ Q.room

theorem enough14 : opSet omegaK (Q.d+14) ⊆ opSet omegaK actionDepth :=
  opSet_mono _ ((Nat.add_le_add_left (by decide : 14 ≤ 15) Q.d).trans Q.room)

variable {Q T}

/-- In the comparison from the base net only the placement and the
chosen triple matter. In particular there is no dependence of the chart
formulas on the choice of weights or the successful cases. -/
theorem good (Q : Scales) (a : Q.Draw) (t : TripleIndex) :
    let X := globalPt Q.G zetaO (fun v => (a v).val)
    Good (X t.val.1) (X t.val.2.1) (X t.val.2.2) :=
  globalPt_good Q.same Q.red (Nine.quadratic Q.root_cube Q.root_ne)
    (fun v => (a v).property) t

theorem odd_unsafe (Q : Scales) (core : Core T) (a : Q.Draw) :
    mass T.wt (fun i => Q.odd T a i ∧ i.1.val ∉ T.safeIn omegaK actionDepth) ≤ allowance := by
  obtain ⟨v⟩ := Q.inhabited
  have hm := liftMatrix_retained Q.same Q.red (m := fun u => (a u).val) (a v).property
  have labels := fun i => Q.room7 (draw_mem_ops (M := Q.G.emb.mapMatrix
      (liftMatrix Q.G (fun u => (a u).val))) Q.root_mem
      (liftMatrix_small Q.global_small (fun u => (a u).val)) i)
  have pos : 0 < actionDepth := lt_of_lt_of_le (by decide : 0 < 2^32) depth_lower
  have u := core.boundary.odd_in core.tests pos Q.root_cube Q.root_ne hm labels
  apply u.trans
  have lower : (2:ℝ)^32 ≤ actionDepth := by exact_mod_cast depth_lower
  exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) lower).trans (by norm_num [allowance])

/-- The original event is assigned to one or more admissible triangles
except for a prescribed loss, before discarding the one common boundary. -/
def Selection (Q : Scales) (T : Table Ground)
    (D : Q.Draw → TripleIndex → T.Active → Prop) :=
  ∀ a, mass T.wt (fun i => Q.odd T a i ∧ i.1.val ∈ T.safeIn omegaK actionDepth ∧
    ¬ ∃ t, D a t i) ≤ allowance

theorem Selection.candidates {D : Q.Draw → TripleIndex → T.Active → Prop}
    (h : Selection Q T D) (core : Core T) (a : Q.Draw) :
    Candidates T.wt (Q.odd T a) (D a) := by
  apply le_trans _ ((mass_or T.wt_nn (Q.odd_unsafe core a) (h a)).trans_eq
    (show allowance+allowance = 2*allowance by ring))
  apply mass_mono T.wt_nn
  rintro i ⟨odd,no⟩
  by_cases s : i.1.val ∈ T.safeIn omegaK actionDepth
  · exact Or.inr ⟨odd,s,no⟩
  exact Or.inl ⟨odd,s⟩

/-- All lists and events are in the prescribed operation table. The
particular choices of the successful geometric alternatives may use the
weights and colors in the table. -/
structure Stage (Q : Scales) (T : Table Ground) where
  nets : Q.Nets
  A : Q.V → T.Active → Prop
  E : Q.V → T.Active → Prop
  M : Q.V → T.Active → Prop
  errors : Q.V → ℝ
  offset : Q.V → Ground
  obs : Q.Observations T A E errors offset
  protectedE : Protected T omegaK actionDepth E
  baseMove : BaseMovement T omegaK actionDepth E Q.place nets.baseDepth
  planeMove : PlaneMovement T omegaK actionDepth M Q.place nets.compareDepth nets.old
  horizontalList : Finset (RatFunc Ground)
  newList : Finset (RatFunc Ground)
  stages : Stages T.wt E (DSlots Q.place nets.baseDepth)
  stages_spec : Staged T stages horizontalList (nets.old.image sec) newList (baseList nets.baseReps)
  piece : Q.Draw → TripleIndex → T.Active → Prop
  supported : Q.Draw → TripleIndex → T.Active → Prop
  select : Selection Q T piece
  branches : ∀ a t, Branch T omegaK actionDepth (Q.good a t)
    horizontalList newList (piece a t) (supported a t)
  comparisons : ∀ a t, Comparisons T (Q.good a t)
    (nets.old.image sec) (aUnion nets.planeReps nets.old)
    (piece a t) (supported a t) E M A (fun v i => Q.orderPass T offset v t i a)

theorem Stage.false_of_core (b : Stage Q T) (core : Core T) : False := by
  apply b.obs.no_cover core b.stages b.piece (b.select.candidates core)
  intro a t
  apply Classical.choice
  exact (b.obs.joint core).actual_transports (P := Q.place) (m₀ := Q.m)
    rfl rfl Q.root_cube Q.root_ne Q.root_mem b.nets.baseOK b.nets.planeOK
    b.nets.depth b.nets.room b.nets.smallList b.nets.sufficient
    b.protectedE b.stages_spec b.baseMove b.planeMove a t (b.branches a t) (b.comparisons a t)

#print axioms odd_unsafe
#print axioms Selection.candidates
#print axioms Stage.false_of_core
end ConcreteF.Scales
