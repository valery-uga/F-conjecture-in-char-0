import LocalHessePole
import FRDrawJoint
import FROddCRT
import PoleAggregate

/-!
# A global pole reduces to the pole in each local matrix

The actual pole depends on a simultaneous lift of the matrix tuple.
Its first residue at v is determined by the v-coordinate alone. Thus
the rate estimate applies to the very same global draw used for the
nine-point event and the odd transfer.
-/
open scoped Classical Matrix BigOperators
open RationalSections.Rooted
open ConcreteF.SecondChart
noncomputable section
namespace ConcreteF.Final

namespace QuotientLift
variable {O K R B : Type*} [CommRing O] [Field K] [CommRing R] [CommRing B]

/-- The value of a fraction in the quotient. The value 0 on unreducible
inputs is immaterial because all applications supply a reduction. -/
def residue (L : QuotientLift O K R) (x : K) : R :=
  if h : ∃ y, L.Reduces x y then Classical.choose h else 0

def firstResidue (L : QuotientLift O K R) (π : R →+* B) (x : K) : B :=
  π (L.residue x)

variable {L : QuotientLift O K R} {x : K} {y : R}

theorem Reduces.residue_eq (e : L.Reduces x y) : L.residue x = y := by
  have h : ∃ y, L.Reduces x y := ⟨y,e⟩
  rw [residue, dif_pos h]
  exact (Classical.choose_spec h).unique e

theorem Reduces.firstResidue_eq (e : L.Reduces x y) (π : R →+* B) :
    L.firstResidue π x = π y := congrArg π e.residue_eq

end QuotientLift

variable {O K V : Type*} [CommRing O] [Field K]
    {R Z : V → Type*} [∀ v, CommRing (R v)] [∀ v, CommRing (Z v)]

/-- Slope and intercept of a point of the lifted configuration. -/
def globalPt (G : QuotientLift O K (∀ v, R v)) (ζ : O) (m : ∀ v, Mat3 (R v)) :
    Hesse → Pt K :=
  drawPt (G.emb ζ) (G.emb.mapMatrix (liftMatrix G m))

/-- The parameter c of equation (5.3) in the coefficient field. -/
def globalPole (G : QuotientLift O K (∀ v, R v)) (ζ : O) (t : TripleIndex)
    (m : ∀ v, Mat3 (R v)) : K :=
  let X := globalPt G ζ m
  pole (X t.val.1) (X t.val.2.1) (X t.val.2.2)

def globalPoleTest (G : QuotientLift O K (∀ v, R v)) (L : ∀ v, QuotientLift O K (R v))
    (ζ : O) (π : ∀ v, R v →+* Z v) (v : V) (t : TripleIndex)
    (a : JointDraw (fun v => (L v).red ζ)) (b : Z v) : Prop :=
  (L v).firstResidue (π v) (globalPole G ζ t (fun u => (a u).val)) = b

variable {G : QuotientLift O K (∀ v, R v)} {L : ∀ v, QuotientLift O K (R v)}
    {ζ : O} [∀ v, Nontrivial (R v)]
    (same : ∀ v, (L v).emb = G.emb) (red : ∀ v x, (L v).red x = G.red x v)

include same red

theorem globalPt_good [Nonempty V] (hz : (G.emb ζ)^2 + G.emb ζ + 1 = 0)
    {m : ∀ v, Mat3 (R v)} (hm : ∀ v, retained ((L v).red ζ) (m v)) (t : TripleIndex) :
    let X := globalPt G ζ m
    Good (X t.val.1) (X t.val.2.1) (X t.val.2.2) := by
  obtain ⟨v⟩ := ‹Nonempty V›
  exact draw_good hz (liftMatrix_retained same red (hm v)) t.property

theorem globalPole_reduces {m : ∀ v, Mat3 (R v)} {v : V}
    (hm : retained ((L v).red ζ) (m v)) (t : TripleIndex) :
    let X := drawPt ((L v).red ζ) (m v)
    (L v).Reduces (globalPole G ζ t m)
      (poleAt (X t.val.1) (X t.val.2.1) (X t.val.2.2)) :=
  (liftMatrix_reduces same red hm t.val.1).pole
    (liftMatrix_reduces same red hm t.val.2.1)
    (liftMatrix_reduces same red hm t.val.2.2) (hm.2.2 _ _ t.property.2.2.1)

theorem globalPole_firstResidue (π : ∀ v, R v →+* Z v) {m : ∀ v, Mat3 (R v)} {v : V}
    (hm : retained ((L v).red ζ) (m v)) (t : TripleIndex) :
    let X := drawPt ((L v).red ζ) (m v)
    (L v).firstResidue (π v) (globalPole G ζ t m) =
      π v (poleAt (X t.val.1) (X t.val.2.1) (X t.val.2.2)) :=
  (globalPole_reduces same red hm t).firstResidue_eq (π v)

/-- Identical local matrices force identical residues, even if the two
global lifts depend differently on every other coordinate. -/
theorem globalPole_independent (π : ∀ v, R v →+* Z v)
    {m m' : ∀ v, Mat3 (R v)} {v : V}
    (hm : retained ((L v).red ζ) (m v)) (eq : m v = m' v) (t : TripleIndex) :
    (L v).firstResidue (π v) (globalPole G ζ t m) =
    (L v).firstResidue (π v) (globalPole G ζ t m') := by
  have hm' : retained ((L v).red ζ) (m' v) := eq ▸ hm
  rw [globalPole_firstResidue same red π hm,globalPole_firstResidue same red π hm',eq]

theorem globalPoleTest_eq (ζ : O) (π : ∀ v, R v →+* Z v) :
    globalPoleTest G L ζ π = poleTest (fun v => (L v).red ζ) π := by
  funext v t a b
  unfold globalPoleTest
  rw [globalPole_firstResidue same red π (m := fun u => (a u).val) (a v).property]
  rfl

variable [Fintype V] [DecidableEq V] [∀ v, Fintype (R v)] [∀ v, Nontrivial (Z v)]

/-- Uniform finite first-residue bound for the pole parameter *in K*. -/
theorem global_pole_rate
    (hz : ∀ v, ((L v).red ζ)^2 + (L v).red ζ + 1 = 0)
    (hr : ∀ v, nonunitRate (R v) ≤ 1/2^816)
    (π : ∀ v, R v →+* Z v) (v : V) (t : TripleIndex) (b : Z v) :
    prob (fun a => globalPoleTest G L ζ π v t a b) ≤ 2/(2^816:ℝ) := by
  rw [globalPoleTest_eq same red ζ π]
  exact joint_pole_rate (ζ := fun v => (L v).red ζ) hz hr π v t b

/-- Interface for a cap on the first residues of all passing poles on a row.
The cap can depend on the row and place but covers every triple and every
simultaneous matrix. -/
theorem global_pole_control {I : Type*} [Fintype I]
    (hz : ∀ v, ((L v).red ζ)^2 + (L v).red ζ + 1 = 0)
    (hr : ∀ v, nonunitRate (R v) ≤ 1/2^816)
    (π : ∀ v, R v →+* Z v)
    (w : V → I → ℝ) (exc : V → I → Prop)
    (pass : V → TripleIndex → I → JointDraw (fun v => (L v).red ζ) → Prop)
    (nn : ∀ v i, 0 ≤ w v i) (total : (∑ v, ∑ i, w v i) ≤ 1)
    (hexc : (∑ v, mass (w v) (exc v)) ≤ 198/(2^24:ℝ))
    (cap : ∀ v i, 0 < w v i → ¬exc v i →
      ∃ T : Finset (Z v), (T.card : ℝ) ≤ 2^24 ∧
        ∀ t a, pass v t i a →
          (L v).firstResidue (π v) (globalPole G ζ t (fun u => (a u).val)) ∈ T) :
    PoleControl Z w pass (globalPoleTest G L ζ π) exc := by
  refine ⟨nn,total,hexc,global_pole_rate same red hz hr π,?_⟩
  intro v i hi nx
  obtain ⟨T,hT,g⟩ := cap v i hi nx
  exact ⟨T,hT,fun t a hp => ⟨_,g t a hp,rfl⟩⟩

#print axioms globalPt_good
#print axioms globalPole_independent
#print axioms global_pole_rate
#print axioms global_pole_control
end ConcreteF.Final
