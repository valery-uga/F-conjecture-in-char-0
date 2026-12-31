import LocalHesseTable
import FRPoleOffset

/-!
# The common shift law for the actual matrix sampling experiment

Use one choice of representatives of the product of the period rings.
The shift data are determined by the two systems of lifts and the
integral cube root. One finite list of offsets suffices simultaneously
for every candidate pole and every ratio of constants.
-/
open scoped Classical Matrix BigOperators
open ConcreteF.Final.PoleData
noncomputable section
namespace ConcreteF.Final

variable {O K V : Type*} [CommRing O] [Field K]
    {R R' Z : V → Type*}
    [∀ v, CommRing (R v)] [∀ v, CommRing (R' v)] [∀ v, CommRing (Z v)]

def poleLift (G' : QuotientLift O K (∀ v, R' v)) (a : ∀ v, R' v) : K :=
  G'.emb (G'.lift a)

theorem poleLift_inj (G' : QuotientLift O K (∀ v, R' v)) :
    Function.Injective (poleLift G') :=
  G'.inj.comp (Function.LeftInverse.injective (show Function.LeftInverse G'.red G'.lift from G'.sec))

theorem poleLift_reduces {G' : QuotientLift O K (∀ v, R' v)}
    {L' : ∀ v, QuotientLift O K (R' v)}
    (same' : ∀ v, (L' v).emb = G'.emb) (red' : ∀ v x, (L' v).red x = G'.red x v)
    (v : V) (a : ∀ u, R' u) : (L' v).Reduces (poleLift G' a) ((Pi.evalRingHom R' v) a) := by
  have h := (L' v).reduces_emb (G'.lift a)
  rw [same',red',G'.sec] at h
  exact h

theorem eval_surj (R' : V → Type*) [∀ v, CommRing (R' v)] (v : V) :
    Function.Surjective (Pi.evalRingHom R' v) :=
  Function.surjective_eval v

variable [∀ v, Nontrivial (R' v)]

/-- The period data for a given place, fixed before any coloring. -/
def jointPeriods (G : QuotientLift O K (∀ v, R v)) (L : ∀ v, QuotientLift O K (R v))
    (G' : QuotientLift O K (∀ v, R' v)) (L' : ∀ v, QuotientLift O K (R' v))
    (ζ : O) (v : V) :
    PoleData (R' v) K (Arguments (PoleSample L ζ) (∀ u, R' u)) :=
  fromLifts (L' v) (Pi.evalRingHom R' v) (poleLift G')
    (poleArgument G L ζ) (poleC G L L' ζ v)

section Offset

variable {A C S : Type*} [CommRing A] [CommRing S] [Nontrivial S]
    [Fintype A] [Fintype C] [Fintype S]

/-- Explicit finite bound, regularity, and zero reduction for every word.
The finite index types are left abstract when forming the digit products. -/
def ValidPeriodOffset (E : QuotientLift O K S) (ρ : A →+* S) (u : A → K)
    (d : C → K) (c : C → S) (ξ : K) : Prop :=
  ∃ n : ℕ, n ≤ Fintype.card (Codes S A C) ∧ ξ = n • (Fintype.card S : K) ∧
    E.Reduces ξ 0 ∧ (fromLifts E ρ u d c).regularOffset u d ξ ∧
    ∀ a, E.Reduces ((fromLifts E ρ u d c).shift ξ a) 0

theorem valid_period_offset [CharZero K]
    (E : QuotientLift O K S) (ρ : A →+* S) (u : A → K)
    (d : C → K) (c : C → S) (hu : ∀ a, E.Reduces (u a) (ρ a))
    (hd : ∀ i, E.Reduces (d i) (c i)) (hc : ∀ i, IsUnit (c i) ∧ IsUnit (c i-1)) :
    ∃ ξ, ValidPeriodOffset E ρ u d c ξ := by
  have e : E.Reduces (Fintype.card S : K) 0 := by
    simpa only [map_natCast, Nat.cast_card_eq_zero] using
      E.reduces_emb (Fintype.card S : O)
  have ne : (Fintype.card S : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  obtain ⟨n,hn,hz,reg⟩ := pick_offset hd hc ρ u ne e
  exact ⟨n • (Fintype.card S : K),n,hn,rfl,hz,reg,shift_reduces hu hd hc hz⟩

end Offset

variable [Fintype V] [DecidableEq V]
    [∀ v, Nontrivial (R v)] [∀ v, Fintype (R v)]
    [∀ v, Fintype (R' v)] [∀ v, Nontrivial (Z v)]
    {G : QuotientLift O K (∀ v, R v)}
    {G' : QuotientLift O K (∀ v, R' v)}
    {L : ∀ v, QuotientLift O K (R v)} {L' : ∀ v, QuotientLift O K (R' v)}
    {π : ∀ v, R v →+* Z v} {π' : ∀ v, R' v →+* Z v}
    (same : ∀ v, (L v).emb = G.emb) (red : ∀ v x, (L v).red x = G.red x v)
    (link : ∀ v, (L v).DepthLink (L' v) (π v) (π' v))

/-- A simultaneous offset valid at every place, for the whole candidate list. -/
def JointOffsets (G : QuotientLift O K (∀ v, R v)) (L : ∀ v, QuotientLift O K (R v))
    (G' : QuotientLift O K (∀ v, R' v)) (L' : ∀ v, QuotientLift O K (R' v))
    (ζ : O) (ξ : V → K) : Prop :=
  ∀ v, ValidPeriodOffset (L' v) (Pi.evalRingHom R' v) (poleLift G')
    (poleArgument G L ζ) (poleC G L L' ζ v) (ξ v)

include same red link in
theorem joint_offsets_exist [CharZero K]
    (same' : ∀ v, (L' v).emb = G'.emb) (red' : ∀ v x, (L' v).red x = G'.red x v)
    (ζ : O) : ∃ ξ, JointOffsets G L G' L' ζ ξ := by
  choose ξ h using fun v => valid_period_offset (L' v) (Pi.evalRingHom R' v)
    (poleLift G') (poleArgument G L ζ) (poleC G L L' ζ v) (poleLift_reduces same' red' v)
    (poleC_reduces same red link ζ v) (poleC_units same red link ζ v)
  exact ⟨ξ,h⟩

end ConcreteF.Final

namespace ConcreteF.Table

open ConcreteF.Final ConcreteF.Motions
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

/-- Specialization of the aggregate bound to the simultaneous lift of
all the constant probes and the common period law. There is no extra
assumption on the chosen representatives or the affine transformations. -/
theorem lifted_pole_control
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
    (pass : V → T.Active → PoleSample L ζ → Prop)
    (ξ : V → K)
    (tests : ∀ p, T.PoleInputs (poleLift G') p (T.namedPositive W p) (Pi.evalRingHom R')
      (poleC G L L' ζ) pass (jointPeriods G L G' L' ζ) ξ (2^24)) :
    PoleControl Z W (polePass pass) (globalPoleTest G L ζ π)
      (fun v i => overCap (poleRes G L ζ π v) (pass v i) (2^24)) := by
  have mem (a) : RatFunc.C (poleLift G' a) ∈ opSet w b := short a
  have hs (a b') (e : a ≠ b') :
      small w d (PoleData.affine (poleLift G' a) (poleLift G' b') ((poleLift_inj G').ne e)) :=
    (affine_small _ (mem a) (mem b')).mono depth
  exact T.joint_pole_control same red link hz hr h size (poleLift G') (poleLift_inj G')
    (fun a => opSet_mono w (by omega : b ≤ d) (mem a)) hs
    W nn under active disj (Pi.evalRingHom R') (eval_surj R') rare pass
    (jointPeriods G L G' L' ζ) ξ tests

#print axioms ConcreteF.Final.joint_offsets_exist
#print axioms lifted_pole_control
end ConcreteF.Table
