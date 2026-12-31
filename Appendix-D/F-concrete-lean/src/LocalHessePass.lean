import LocalHesseDepth
import FRPoleResidues

/-!
# Supplying the two finite rings for the period count

An input to the period calculation is a single ordered noncollinear triple
and a simultaneous draw of admissible matrices. Multiple samples can give
the same pole. All samples are tested together for each coloring.
-/

open scoped Classical Matrix BigOperators
open ConcreteF.Final.PoleData
noncomputable section
namespace ConcreteF.Final

variable {O K V : Type*} [CommRing O] [Field K]
    {R R' Z : V → Type*} [∀ v, CommRing (R v)] [∀ v, CommRing (R' v)]
    [∀ v, CommRing (Z v)]

abbrev PoleSample (L : ∀ v, QuotientLift O K (R v)) (ζ : O) :=
  TripleIndex × JointDraw (fun v => (L v).red ζ)

def poleArgument (G : QuotientLift O K (∀ v, R v))
    (L : ∀ v, QuotientLift O K (R v)) (ζ : O) (a : PoleSample L ζ) : K :=
  globalPole G ζ a.1 (fun u => (a.2 u).val)

/-- Reduction of the global pole in the ring chosen for the period test. -/
def poleC (G : QuotientLift O K (∀ v, R v)) (L : ∀ v, QuotientLift O K (R v))
    (L' : ∀ v, QuotientLift O K (R' v)) (ζ : O) (v : V) (a : PoleSample L ζ) : R' v :=
  (L' v).residue (poleArgument G L ζ a)

/-- First residue of the global pole, computed in the matrix ring. -/
def poleRes (G : QuotientLift O K (∀ v, R v)) (L : ∀ v, QuotientLift O K (R v))
    (ζ : O) (π : ∀ v, R v →+* Z v) (v : V) (a : PoleSample L ζ) : Z v :=
  (L v).firstResidue (π v) (poleArgument G L ζ a)

variable {G : QuotientLift O K (∀ v, R v)}
    {L : ∀ v, QuotientLift O K (R v)} {L' : ∀ v, QuotientLift O K (R' v)}
    {π : ∀ v, R v →+* Z v} {π' : ∀ v, R' v →+* Z v}

section Depth
variable [∀ v, Nontrivial (R v)] [∀ v, Nontrivial (Z v)]
    (same : ∀ v, (L v).emb = G.emb) (red : ∀ v x, (L v).red x = G.red x v)
    (link : ∀ v, (L v).DepthLink (L' v) (π v) (π' v))

include same red link

theorem poleC_reduces (ζ : O) (v : V) (a : PoleSample L ζ) :
    (L' v).Reduces (poleArgument G L ζ a) (poleC G L L' ζ v a) :=
  (globalPole_depth same red link (m := fun u => (a.2 u).val) (a.2 v).property a.1).1

theorem poleC_residue (ζ : O) (v : V) (a : PoleSample L ζ) :
    poleRes G L ζ π v a = π' v (poleC G L L' ζ v a) :=
  (globalPole_depth same red link (m := fun u => (a.2 u).val) (a.2 v).property a.1).2.1

theorem poleC_units (ζ : O) (v : V) (a : PoleSample L ζ) :
    IsUnit (poleC G L L' ζ v a) ∧ IsUnit (poleC G L L' ζ v a - 1) :=
  (globalPole_depth same red link (m := fun u => (a.2 u).val) (a.2 v).property a.1).2.2

theorem poleC_diff (ζ : O) (v : V) (a b : PoleSample L ζ) :
    poleRes G L ζ π v a ≠ poleRes G L ζ π v b →
      IsUnit (poleC G L L' ζ v a - poleC G L L' ζ v b) :=
  globalPole_depth_ne same red link
    (m := fun u => (a.2 u).val) (m' := fun u => (b.2 u).val)
    (a.2 v).property (b.2 v).property a.1 b.1
end Depth

section Count
variable {I : Type*} [Fintype I] [Fintype V] [DecidableEq V]
    [∀ v, Fintype (R v)] [∀ v, Nontrivial (R v)]
    [∀ v, Fintype (Z v)] [∀ v, Nontrivial (Z v)] {ζ : O}
    (same : ∀ v, (L v).emb = G.emb) (red : ∀ v x, (L v).red x = G.red x v)
    (hz : ∀ v, ((L v).red ζ)^2 + (L v).red ζ + 1 = 0)
    (hr : ∀ v, nonunitRate (R v) ≤ 1/2^816)

def polePass (pass : V → I → PoleSample L ζ → Prop) (v : V) (t : TripleIndex)
    (i : I) (a : JointDraw (fun v => (L v).red ζ)) : Prop := pass v i (t,a)

omit [∀ v, Fintype (R v)] [∀ v, Nontrivial (R v)] [∀ v, Nontrivial (Z v)]
  [Fintype I] [Fintype V] [DecidableEq V] in
theorem residue_mem_of_pass (pass : V → I → PoleSample L ζ → Prop)
    (v : V) (i : I) (t : TripleIndex) (a : JointDraw (fun v => (L v).red ζ))
    (hp : polePass pass v t i a) :
    (L v).firstResidue (π v) (globalPole G ζ t (fun u => (a u).val)) ∈
      residueSet (poleRes G L ζ π v) (pass v i) :=
  residueSet_mem.mpr ⟨(t,a),hp,rfl⟩

include same red hz hr

theorem pole_control_of_exceptions (π : ∀ v, R v →+* Z v) (w : V → I → ℝ)
    (pass : V → I → PoleSample L ζ → Prop)
    (nn : ∀ v i, 0 ≤ w v i) (total : (∑ v, ∑ i, w v i) ≤ 1)
    (exc : (∑ v, mass (w v) (fun i =>
      2^24 < ((residueSet (poleRes G L ζ π v) (pass v i)).card : ℝ))) ≤ 198/(2^24:ℝ)) :
    PoleControl Z w (polePass pass) (globalPoleTest G L ζ π)
      (fun v i => 2^24 < ((residueSet (poleRes G L ζ π v) (pass v i)).card : ℝ)) := by
  apply global_pole_control same red hz hr π w _ _ nn total exc
  intro v i _ ne
  exact ⟨_, le_of_not_gt ne, residue_mem_of_pass pass v i⟩

/-- The form used with the weights restricted to disjoint named pieces. -/
theorem pole_control_restricted (π : ∀ v, R v →+* Z v) (w : I → ℝ) (E : V → I → Prop)
    (pass : V → I → PoleSample L ζ → Prop)
    (nn : ∀ i, 0 ≤ w i) (total : (∑ v, mass w (E v)) ≤ 1)
    (exc : (∑ v, mass w (fun i => E v i ∧
      2^24 < ((residueSet (poleRes G L ζ π v) (pass v i)).card : ℝ))) ≤ 198/(2^24:ℝ)) :
    PoleControl Z (fun v i => w i * flag (E v i)) (polePass pass) (globalPoleTest G L ζ π)
      (fun v i => 2^24 < ((residueSet (poleRes G L ζ π v) (pass v i)).card : ℝ)) := by
  refine pole_control_of_exceptions same red hz hr π _ pass
    (fun v i => mul_nonneg (nn i) (flag_nn _)) total ?_
  simpa only [mass, flag_and, mul_assoc] using exc

end Count
#print axioms poleC_residue
#print axioms poleC_diff
#print axioms pole_control_restricted
end ConcreteF.Final
