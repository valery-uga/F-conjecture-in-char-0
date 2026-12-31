import ObserveStage

/-! A uniform bound for the three interpolation coefficients at all places. -/
open scoped Classical
open ConcreteF.CRT ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy.Signed
open RationalSections RationalSections.LabelHeight
open RationalSections.Localization (AllPlaces placeNorm)
open RatFunc (C)
open ExplicitCurve (P E)
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {x : ℕ} {a b c : Ground}
variable {m d : ℕ} {A : Type} {v : AllPlaces Ground} {s : ℕ}
    {u y z : A → Ground} {linear starred : Bool}

open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.TriEnergy
variable {N : ℕ}

structure Schedule (N : ℕ) where
  B : ℕ → ℕ
  D : ℕ → ℕ
  big : ∀ i, primeP ≤ B i
  base : ∀ i, B i ≤ D i
  request : ℕ → ℕ
  room : ∀ i < N, B (i+1) ≤ request i
  narrow : ∀ i < N, nextWidth (request i) ≤ B i
  later : ∀ i < N, E (D i) ≤ D (i+1)

theorem before (x : ℕ) : E x ≤ nextWidth x :=
  (E.grows _).trans ((Nat.le_add_right _ 3).trans (E.grows _))

namespace Schedule
variable (s : Schedule N)

theorem gap (i : ℕ) (hi : i < N) : 2*s.B (i+1) ≤ s.B i :=
  (width_cost (s.big _)).2.1.trans ((E.mono (s.room i hi)).trans ((before _).trans (s.narrow i hi)))

def ladder : Ladder N where
  depth := s.D
  width i := (s.B i:ℝ)⁻¹
  nn _ := inv_nonneg.mpr (Nat.cast_nonneg _)
  step i hi := (Nat.add_le_add le_rfl (by decide : 1 ≤ 4)).trans
    ((width_cost ((s.big i).trans (s.base i))).2.2.trans (s.later i hi))
  grow i hi := by
    have b (j) := primeP_prime.pos.trans_le (s.big j)
    have z := b i
    have t := b (i+1)
    rw [←two_mul,←div_eq_mul_inv,←one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact_mod_cast s.gap i hi

theorem narrow_list {i : ℕ} (hi : i < N) :
    s.ladder.inner i linear v ⊆ box linear v (s.D i) (nextWidth (s.request i):ℝ)⁻¹ :=
  box_mono le_rfl (WordEst.inv_mono (Regular.p100 ((s.big (i+1)).trans
    ((s.room i hi).trans ((E.grows _).trans (before _))))) (s.narrow i hi))

theorem later_list {i : ℕ} (hi : i < N) :
    box linear v (E (s.D i)-1) ((s.B (i+1):ℝ)⁻¹/2) ⊆ s.ladder.tests i linear v :=
  box_mono (Nat.sub_le_sub_right (s.later i hi) _) le_rfl

#print axioms narrow_list
end Schedule
end ConcreteF.Windows.Observe
