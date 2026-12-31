import ObserveParameters

open scoped Classical
open ExplicitCurve RationalSections
open ConcreteF.CRT ConcreteF.CRT.Lattice ConcreteF.Final
open ConcreteF.TriEnergy ConcreteF.TriEnergy.Signed
open ConcreteF.TriEnergy.Residual.FixedField
open ConcreteF.JointWindow (inner)
open RationalSections.Localization (placeNorm AllPlaces)
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 1200000
set_option maxRecDepth 4900
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {x m : ℕ}

theorem near_units (big : primeP ≤ x) (size : m ≤ P x) :
    ∃ f : Fin m → Groundˣ, Function.Injective f ∧
      ∀ i, RatFunc.C (f i).val ∈ opSet omegaK (E x) ∧
        ∀ v ∈ sites x, placeNorm v ((f i).val-1) < (x:ℝ)⁻¹ := by
  obtain ⟨s,inj,close⟩ := param_list big size (a:=1) (by rw [map_one]; exact opSet_one _ _)
  obtain ⟨v⟩ := sites_nonempty x
  have ne (i) : s i ≠ 0 := by
    intro eq
    have h := (close i).2 _ v.property
    rw [eq,zero_sub,map_neg_eq_map,map_one] at h
    exact (LinearChild.top big).not_gt h
  exact ⟨fun i => Units.mk0 (s i) (ne i),fun _ _ h => inj (congrArg Units.val h),close⟩

theorem near_shifts (big : primeP ≤ x) (size : m ≤ P x) :
    ∃ f : Fin m → Ground, Function.Injective f ∧
      ∀ i, RatFunc.C (f i) ∈ opSet omegaK (E x) ∧
        ∀ v ∈ sites x, placeNorm v (f i) < (x:ℝ)⁻¹ := by
  simpa only [sub_zero] using param_list big size (a:=0) (by rw [map_zero]; exact opSet_zero _ _)

#print axioms near_units
#print axioms near_shifts
end ConcreteF.Windows.Observe
