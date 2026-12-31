import CRTLatticeMeasure
import ResidualCells

/-!
# Rounding with the equivariance hypotheses used for quadrature
-/
open scoped Classical NumberField
open NumberField ExplicitCurve
open ConcreteF.TriEnergy.Residual
noncomputable section
namespace ConcreteF.CRT.Lattice
set_option exponentiation.threshold 2048
set_option maxRecDepth 3900
set_option maxHeartbeats 1000000
attribute [local irreducible] ConcreteF.dimD ConcreteF.primeP

def integers (P : Finset Place) : Subring Ground where
  carrier := {x | IntegralAway P x}
  zero_mem' := by
    change IntegralAway P 0
    intro v _
    rw [map_zero]
    exact zero_le_one
  one_mem' := by
    change IntegralAway P 1
    intro v _
    exact (map_one _).le
  add_mem' := by
    intro x y hx hy
    exact IntegralAway.add hx hy
  neg_mem' := by
    intro x hx
    change IntegralAway P x at hx
    change IntegralAway P (-x)
    intro v hv
    rw [map_neg_eq_map]
    exact hx _ hv
  mul_mem' := by
    intro x y hx hy
    change IntegralAway P x at hx
    change IntegralAway P y at hy
    change IntegralAway P (x*y)
    intro v hv
    rw [map_mul]
    exact mul_le_one₀ (hx _ hv) ((valAt v).nonneg _) (hy _ hv)

@[simp] theorem mem_integers (P : Finset Place) (x : Ground) :
    x ∈ integers P ↔ IntegralAway P x := Iff.rfl

theorem atlas (P : Finset Place) [MeasurableSpace (Space P)] [BorelSpace (Space P)]
    {M N : ℕ} (hm : 0 < M) (hn : 0 < N) (suit : Suitable P M) :
    Cells (integers P).toAddSubgroup (diagonal P N) (fullRound P hm hn) :=
   ⟨fiber_measurable P hm hn suit, fun z => (fullRound_spec hm hn z).1,
     fun z _ h => fullRound_add hm hn suit z h⟩

#print axioms atlas
end ConcreteF.CRT.Lattice
