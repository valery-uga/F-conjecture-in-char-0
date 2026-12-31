import FRPoleAll
import FRPoleOffset

/-!
# The actual passing event on field labels

For a row of the finite table, passage at a pole is an equality of two
Boolean readings for every tested increment. The tests include all lifts
and all common shifts. The numerical upper estimate needs only movement at
the three anchor labels on the corresponding finite lists.
-/

open scoped Classical BigOperators
open RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.Final.PoleData
noncomputable section
namespace ConcreteF.Table

variable {k O A C V : Type*} [Field k] [CommRing O] [CommRing A]
    [Fintype A] [Fintype C] (T : Table k)

section One
variable {R : Type*} [CommRing R] [Fintype R]

/-- The tests for the particular naming p on the two lines. -/
def passAt (P : PoleData R k (Arguments C A)) (π : A →+* R) (u : A → k)
    (d : C → k) (ξ : k) (p : Paint) (i : T.Active) (t : C) : Prop :=
  ∀ z y, goodRatio π u (T.constantAt p i) z y →
    ∀ (r : R) (a : Word R (Arguments C A)),
    let b := P.b r + P.shift ξ a
    T.rayB p i z b ↔ T.rayB p i z (b + increment z (d t) (ratioAt u y))

def candidate (P : PoleData R k (Arguments C A)) (π : A →+* R) (u : A → k)
    (d : C → k) (ξ : k) (i : T.Active) (t : C) : Prop :=
  ∀ p, T.poleNaming p i → T.passAt P π u d ξ p i t

theorem pass_to_periods [Nontrivial R] (L : QuotientLift O k R) (π : A →+* R)
    (u : A → k) (d : C → k) (c : C → R) (ξ : k)
    (p : Paint) (i : T.Active) (t : C)
    (pass : T.passAt (fromLifts L π u d c) π u d ξ p i t)
    (z : Bool) (y : A × A × A) (good : goodRatio π u (T.constantAt p i) z y) :
    ∃ j, (fromLifts L π u d c).step j = Ring.inverse (c t - endpoint R z) *
      (residueRatio π y - (1-endpoint R z)) ∧
      (fromLifts L π u d c).passes ξ (fun s => flag (T.rayB p i z s)) j := by
  refine ⟨(z,t,y),?_,?_⟩
  · simp only [fromLifts,if_pos good.1]
  intro r a
  have e : (fromLifts L π u d c).inc (z,t,y) = increment z (d t) (ratioAt u y) := by
    simp only [fromLifts,if_pos good.1]
  rw [e]
  exact congrArg flag (propext (pass z y good r a))

theorem poleNaming.notB {p : Paint} {i : T.Active} (h : T.poleNaming p i) (z : Bool) :
    T.constantAt p i (endpoint k z) ≠ 1 := by
  cases z
  · exact h.1 ▸ (by decide : (2:Fin 4) ≠ 1)
  exact h.2.1 ▸ (by decide : (3:Fin 4) ≠ 1)

theorem rayB_zero_diff {p : Paint} {i : T.Active} (h : T.poleNaming p i)
    (z : Bool) (s : k) (atZero : T.rayB p i z s) :
    T.colors i (poleRay z s) ≠ T.colors i (RatFunc.C (endpoint k z)) := by
  intro eq
  apply poleNaming.notB T h z
  unfold constantAt
  rw [← eq]
  exact atZero

theorem rayB_one_diff {p : Paint} {i : T.Active} (h : T.poleNaming p i)
    (z : Bool) (s : k) (atOne : ¬T.rayB p i z (1+s)) :
    T.colors i (poleRay z (1+s)) ≠ T.colors i RatFunc.X := by
  intro eq
  apply atOne
  rw [rayB,eq]
  exact h.2.2

end One

section All
variable [Fintype V] {R : V → Type*} [∀ v, CommRing (R v)]
    [∀ v, Fintype (R v)]

def ShiftControl (P : ∀ v, PoleData (R v) k (Arguments C A)) (ξ : V → k)
    (S : V → T.Active → Prop) (N : ℕ) : Prop :=
  ∃ e₀ e₁ : Bool → V → ℝ,
    (∀ z, (∑ v, e₀ z v) ≤ 1/(N:ℝ)/8) ∧
    (∀ z, (∑ v, e₁ z v) ≤ 1/(N:ℝ)/8) ∧
    (∀ z v a, mass T.wt (fun i => S v i ∧
      T.colors i (poleRay z ((P v).shift (ξ v) a)) ≠
        T.colors i (RatFunc.C (endpoint k z))) ≤ e₀ z v) ∧
    (∀ z v a, mass T.wt (fun i => S v i ∧
      T.colors i (poleRay z (1+(P v).shift (ξ v) a)) ≠ T.colors i RatFunc.X) ≤ e₁ z v)

variable [∀ v, Nontrivial (R v)]

theorem pole_inputs (L : ∀ v, QuotientLift O k (R v))
    (π : ∀ v, A →+* R v) (u : A → k) (d : C → k) (c : ∀ v, C → R v)
    (ξ : V → k) (N : ℕ) (p : Paint) (S : V → T.Active → Prop)
    (named : ∀ v i, S v i → T.poleNaming p i)
    (control : T.ShiftControl (fun v => fromLifts (L v) (π v) u d (c v)) ξ S N) :
    T.PoleInputs u p S π c
      (fun v => T.candidate (fromLifts (L v) (π v) u d (c v)) (π v) u d (ξ v))
      (fun v => fromLifts (L v) (π v) u d (c v)) ξ N := by
  constructor
  · obtain ⟨e₀,e₁,s₀,s₁,h₀,h₁⟩ := control
    refine ⟨e₀,e₁,s₀,s₁,?_,?_⟩
    · intro z v a
      exact (mass_mono T.wt_nn (fun i h => ⟨h.1,
        T.rayB_zero_diff (named v i h.1) z _ h.2⟩)).trans (h₀ z v a)
    intro z v a
    exact (mass_mono T.wt_nn (fun i h => ⟨h.1,
      T.rayB_one_diff (named v i h.1) z _ h.2⟩)).trans (h₁ z v a)
  intro v i hi z t pass y good
  exact T.pass_to_periods (L v) (π v) u d (c v) (ξ v) p i t (pass p (named _ _ hi)) z y good

end All

#print axioms pass_to_periods
#print axioms pole_inputs
end ConcreteF.Table
