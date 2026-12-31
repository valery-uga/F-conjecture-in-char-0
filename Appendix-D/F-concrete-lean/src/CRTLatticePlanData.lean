import ResidualWindow
import CRTLatticeTree
/-! # Numerical size requirements on a family of amplitude words -/
open scoped Classical
open ConcreteF.TriEnergy.Tree
noncomputable section
namespace ConcreteF.TriEnergy.Residual.FixedField

structure PlanCaps {S : Type} [Fintype S] {t : ℝ} (pl : Lengths S t)
    (U : Type) [Fintype U] (B : ℕ) : Prop where
  N : pl.N ≤ B
  stages : pl.stages ≤ B
  generators : Fintype.card U ≤ B
  radial : ∀ j < pl.stages, pl.radial j ≤ B
  total : ∀ j < pl.stages, (∑ i ∈ Finset.range (j+1), pl.lengths i) ≤ B

theorem PlanCaps.mono {S : Type} [Fintype S] {t : ℝ} {pl : Lengths S t}
    {U : Type} [Fintype U] {B C : ℕ} (h : PlanCaps pl U B) (le : B ≤ C) :
    PlanCaps pl U C :=
  ⟨h.N.trans le,h.stages.trans le,h.generators.trans le,
   fun j hj => (h.radial j hj).trans le,fun j hj => (h.total j hj).trans le⟩

#print axioms PlanCaps.mono
end ConcreteF.TriEnergy.Residual.FixedField
