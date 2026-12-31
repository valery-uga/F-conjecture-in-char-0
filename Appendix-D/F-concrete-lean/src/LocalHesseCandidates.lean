import LocalHessePeriods
import FRPoleCandidate

/-!
# PoleControl for the actual field-label passing event

The only color comparison estimates needed by the numerical upper bound
are at 0, 1 and t. No restriction on the numerator, denominator or
distribution of the lifted poles is added to the hypotheses.
-/
open scoped Classical Matrix BigOperators
open ConcreteF.Final ConcreteF.Motions
noncomputable section
namespace ConcreteF.Table

variable {O K V : Type*} [CommRing O] [Field K] [Fintype V] [DecidableEq V]
    {R R' Z : V → Type*}
    [∀ v, CommRing (R v)] [∀ v, Nontrivial (R v)] [∀ v, Fintype (R v)]
    [∀ v, CommRing (R' v)] [∀ v, Nontrivial (R' v)] [∀ v, Fintype (R' v)]
    [∀ v, CommRing (Z v)] [∀ v, Nontrivial (Z v)] [∀ v, Fintype (Z v)]
    {G : QuotientLift O K (∀ v, R v)}
    {G' : QuotientLift O K (∀ v, R' v)}
    {L : ∀ v, QuotientLift O K (R v)} {L' : ∀ v, QuotientLift O K (R' v)}
    {π : ∀ v, R v →+* Z v} {π' : ∀ v, R' v →+* Z v}
    {ζ : O} {w : K} {d b : ℕ} (T : Table K)

def jointCandidate (G : QuotientLift O K (∀ v, R v))
    (L : ∀ v, QuotientLift O K (R v)) (G' : QuotientLift O K (∀ v, R' v))
    (L' : ∀ v, QuotientLift O K (R' v)) (ζ : O) (ξ : V → K)
    (v : V) (i : T.Active) (a : PoleSample L ζ) : Prop :=
  T.candidate (jointPeriods G L G' L' ζ v) (Pi.evalRingHom R' v)
    (poleLift G') (poleArgument G L ζ) (ξ v) i a

variable
    (same : ∀ v, (L v).emb = G.emb) (red : ∀ v x, (L v).red x = G.red x v)
    (link : ∀ v, (L v).DepthLink (L' v) (π v) (π' v))
    (hz : ∀ v, ((L v).red ζ)^2 + (L v).red ζ + 1 = 0)
    (hr : ∀ v, nonunitRate (R v) ≤ 1/2^816)
    (h : T.tests w d) (size : (T.expand w d).card ≤ 2*T.core.card)
    (short : G'.SmallLifts w b) (depth : b + 3 ≤ d)
    (W : V → T.Active → ℝ) (nn : ∀ v i, 0 ≤ W v i) (under : ∀ v i, W v i ≤ T.wt i)
    (active : ∀ v i, 0 < W v i → ∃ p, T.poleNaming p i)
    (disj : ∀ i v v', 0 < W v i → 0 < W v' i → v = v')
    (rare : ∀ v, nonunitRate (R' v) ≤ 1/2)
    (ξ : V → K)
    (control : ∀ p, T.ShiftControl (jointPeriods G L G' L' ζ) ξ (T.namedPositive W p) (2^24))

include same red link hz hr h size short depth nn under active disj rare control

theorem candidate_pole_control :
    PoleControl Z W (polePass (T.jointCandidate G L G' L' ζ ξ)) (globalPoleTest G L ζ π)
      (fun v i => overCap (poleRes G L ζ π v) (T.jointCandidate G L G' L' ζ ξ v i) (2^24)) := by
  apply T.lifted_pole_control same red link hz hr h size short depth W nn under active disj rare
    (T.jointCandidate G L G' L' ζ ξ) ξ
  intro p
  exact T.pole_inputs L' (Pi.evalRingHom R') (poleLift G') (poleArgument G L ζ)
    (poleC G L L' ζ) ξ (2^24) p (T.namedPositive W p) (fun _ _ e => e.2) (control p)

theorem candidate_pole_aggregate :
    (𝔼 a, poleScore W (polePass (T.jointCandidate G L G' L' ζ ξ)) a) < 6/1000 := by
  have : Nonempty (JointDraw (fun v => (L v).red ζ)) :=
    joint_nonempty (ζ := fun v => (L v).red ζ) hz hr
  exact pole_aggregate (T.candidate_pole_control same red link hz hr h size short depth W nn
    under active disj rare ξ control)

#print axioms candidate_pole_control
#print axioms candidate_pole_aggregate
end ConcreteF.Table
