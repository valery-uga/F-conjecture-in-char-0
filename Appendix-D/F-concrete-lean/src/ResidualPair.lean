import ResidualSchedule

/-!
# Horizontal experiment for a prescribed finite target

The arithmetic schedule is independent of the number of targets and
of their weights. Hence any fixed schedule can be used for both level
laws and reused at all amplitude stages that meet the same size bound.
-/
open scoped Classical NumberField
open NumberField RationalSections ExplicitCurve MeasureTheory
open RationalSections.Localization (placeNorm AllPlaces)
open ConcreteF.CRT ConcreteF.CRT.Lattice
open ConcreteF.Final ConcreteF.TriEnergy.Tree
noncomputable section
namespace ConcreteF.TriEnergy.Residual.FixedField
set_option exponentiation.threshold 2048
set_option maxRecDepth 4900
set_option maxHeartbeats 1700000
attribute [local irreducible] ConcreteF.dimD ConcreteF.primeP

variable {P : Finset Place} {I J X : Type} [Fintype I] [LinearOrder I] [Fintype X]
    {o : Offer Groundˣ J} {t : ℝ} {A B C e n : ℕ}
    {S : Finset (AllPlaces Ground)} {f : ↥S → X → Groundˣ} {w : X → ℝ}

def pairCoefficients (bound : scalarBound primeP ≤ A) :
    Coefficients {(1,0)} A where
  d := primeP
  big := le_rfl
  size := bound
  mem b hb := by
    obtain rfl := Finset.mem_singleton.mp hb
    simp only [map_one,map_zero]
    exact ⟨opSet_one _ _,opSet_zero _ _⟩

def targetSeed (size : AimBound f B) (weights : IsLaw w) (paid : B^4 ≤ A)
    (sites : ∀ v, Sum.inr v ∈ S → Ideal.absNorm v.asIdeal ≤ A) :
    Seed P X A where
  base := targetArc P f size.big
  w := w
  valid := weights
  size x := (target_bounded size x).mono (Nat.cast_le.mpr paid)
  outside x v h := target_off f _ x v (fun hv => h (sites v.val hv))

namespace Schedule
variable (s : Schedule I o t A C)

theorem aimed (co : Coefficients {(1,0)} A) (size : AimBound f B) (weights : IsLaw w)
    (paid : B^4 ≤ A) (sites : ∀ v, Sum.inr v ∈ S → Ideal.absNorm v.asIdeal ≤ A) :
    Aimed (s.program co (targetSeed size weights paid sites)) f w B := by
  have b := Nat.le_self_pow (show 4 ≠ 0 by decide) B
  exact ⟨size,b.trans (paid.trans (s.inc.trans (E.grows C))),
    fun v hv => below_extends ((sites v hv).trans s.inc),fun _ => rfl,fun _ _ => rfl⟩

variable [Nonempty I]
include s in
theorem pair (bound : scalarBound primeP ≤ A) (size : AimBound f B)
    (weights : IsLaw w) (paid : B^4 ≤ A)
    (sites : ∀ v, Sum.inr v ∈ S → Ideal.absNorm v.asIdeal ≤ A)
    (hn : 0 < n) (prec : n ≤ B) (depth : supportDepth (E C) ≤ e)
    (T : Table Ground) :
    PairExperiment T o (fun q : ScalarLaw omegaK e t =>
      ∃ u : ↥S → Groundˣ, Nonempty (Coupling q.p w (fun l b =>
        ∀ v : ↥S, placeNorm v.val ((u v).val*l.val/(f v b).val-1) ≤ (n:ℝ)⁻¹) t)) :=
  (s.aimed (pairCoefficients bound) size weights paid sites).pair hn prec depth T

#print axioms pair
end Schedule
end ConcreteF.TriEnergy.Residual.FixedField
