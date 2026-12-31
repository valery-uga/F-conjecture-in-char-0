import Folner
import TableExpanded
import MarksBudgetFixed

/-!
# A finite table at every affordable arithmetic depth

The family is fixed first. The total boundary bound is obtained for the
entire list of bounded-depth motions, including motions selected after
the table has been produced.
-/

open Finset
open scoped Classical
open RationalSections RationalSections.LabelHeight
open ConcreteF.Motions
open ExplicitCurve (E P)
noncomputable section
namespace ConcreteF

variable {k : Type*} [Field k] {w : k} {d : ℕ}

def Table.Boundary (T : Table k) (w : k) (d : ℕ) : Prop :=
  d * (∑ g ∈ pool w d, (T.core.filter fun x => g*x ∉ T.core).card) ≤ T.core.card

theorem table_depth_le (hd : 100 ≤ d) :
    d+E d+4 + (d+E d+4) + d + 12 ≤ P (E d) := by
  have h := E.grows d
  have e : 100 ≤ E d := hd.trans h
  have e₂ : 100 * E d ≤ (E d)^2 := by
    rw [sq]; exact Nat.mul_le_mul_right _ e
  have e₂₀ := Nat.pow_le_pow_right (show 0 < E d by omega) (show 2 ≤ 20 by decide)
  exact (le_trans (by omega) (e₂.trans e₂₀)).trans (Split.power_le _)

theorem folner_table_at (hd : 100 ≤ d) (de : decomposed (opSet w (P (E d)))) :
    ∃ T : Table k, T.tests w d ∧ T.Boundary w d ∧
      (T.expand w d).card ≤ 2*T.core.card ∧
      d*(T.expand w d).card ≤ (d+1)*T.core.card := by
  obtain ⟨F,hF,smallF,total,extra⟩ := folner_expand w hd
  have reduced : decomposed (opSet w (d+E d+4 + (d+E d+4) + d + 12)) :=
    Bounds.decomposition_iff.mpr
      (Compactness.forget (finite_input de) (opSet_mono w (table_depth_le hd)))
  obtain ⟨T,eq,tests⟩ := table_of_depth F hF smallF reduced
  refine ⟨T,tests,?_,?_,?_⟩
  · rw [Table.Boundary,eq]; exact total
  · rw [Table.expand,eq]
    refine Nat.le_of_mul_le_mul_left (extra.trans ?_) (by omega)
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  · rw [Table.expand,eq]; exact extra

/-- This uses the literal H_{10^6} radius of the polynomial list and
the depth supplied by the separate arithmetic packing calculation. -/
theorem folner_table (hd : 100 ≤ d) (hmax : P (E d) ≤ fixedDepth)
    (de : decomposed fixedLabels) :
    ∃ T : Table Ground, T.tests omegaK d ∧
      d * (∑ g ∈ pool omegaK d, (T.core.filter fun x => g*x ∉ T.core).card) ≤ T.core.card ∧
      (T.expand omegaK d).card ≤ 2*T.core.card ∧
      d*(T.expand omegaK d).card ≤ (d+1)*T.core.card :=
  folner_table_at hd (opSet_fixed_smaller hmax de)

#print axioms table_depth_le
#print axioms folner_table_at
#print axioms folner_table

end ConcreteF
