import Family
import MarksBudgetDepth
import MarksBudget

/-!
# A single rational expression set covered by the prescribed integer B

The budget for test depth is H_{999999}[id](x₀). One additional level
covers all denominator products and coordinate growth of the entire set.
The value is protected from reduction, just as for the radius itself.
-/

open scoped Classical
open ExplicitCurve
open RationalSections RationalSections.Configuration RationalSections.LabelHeight
noncomputable section
namespace ConcreteF

set_option exponentiation.threshold 2048 in
theorem fixedDepth_large : primeP ≤ fixedDepth := fixedDepth_large_int

set_option exponentiation.threshold 2048 in
theorem primeP_mod_three : primeP % 3 = 1 := by decide +kernel

set_option exponentiation.threshold 1024 in
theorem fixedDepth_min : 100 ≤ fixedDepth :=
  (show 100 ≤ 2^816 by norm_num).trans (primeP_large.le.trans fixedDepth_large)

/-- A single common multiplication fits the entire depth set into the
unmodified polynomial family. -/
theorem opSet_fixed_packed :
    ∃ u : RatFunc Ground, u ≠ 0 ∧ ∀ x ∈ opSet omegaK fixedDepth,
      u*x ∈ fixedLabels := by
  obtain ⟨u,hu,hit⟩ := opSet_packed primeP_prime primeP_mod_three omegaK_primitive
    fixedDepth_large fixedDepth_min
  exact ⟨u,hu,fun x hx =>
    powerBox_mono omegaK dimD fixedDepth_P_le_radius (hit x hx)⟩

theorem opSet_fixed_restrict (de : decomposed fixedLabels) :
    decomposed (opSet omegaK fixedDepth) :=
  opSet_restrict primeP_prime primeP_mod_three omegaK_primitive
    fixedDepth_large fixedDepth_min fixedDepth_P_le_radius de

theorem opSet_fixed_transfer {s : Finset (RatFunc Ground)}
    (inc : s ⊆ opSet omegaK fixedDepth) (bad : ¬decomposed s) :
    ¬decomposed fixedLabels :=
  fun de => Bounds.extend_failure bad inc (opSet_fixed_restrict de)

theorem opSet_fixed_smaller {d : ℕ} (hd : d ≤ fixedDepth)
    (de : decomposed fixedLabels) : decomposed (opSet omegaK d) :=
  Bounds.decomposition_iff.mpr (Compactness.forget
    (finite_input (opSet_fixed_restrict de)) (opSet_mono _ hd))

#print axioms fixedDepth_eq
#print axioms fixedDepth_schedule
#print axioms fixedDepth_P_le_radius
#print axioms opSet_fixed_packed
#print axioms opSet_fixed_restrict
#print axioms opSet_fixed_transfer

end ConcreteF
