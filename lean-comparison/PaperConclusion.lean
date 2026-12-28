import PaperLocalisation
import ZeroPaper

open Set MeasureTheory RationalSections
open scoped Classical
noncomputable section
namespace ZeroPaper

/-- Same implication from the paper's §3.8 as no_F1_F2. Here we use the
    all-place estimates in Theorem 4.2 and Proposition 4.8 together. -/
theorem no_F1_F2_all_places {p : ℕ} (hp : p.Prime) (large : 2^816 < p) :
    ¬ ∃ ν : Measure (Omega (CyclotomicField (3*p) ℚ)), F1 ν ∧ F2 ν := by
  rintro ⟨ν,h₁,h₂⟩
  have _ : Countable (OneField.field p) := OneField.countable
  obtain ⟨_,arch,⟨z,hz,dz⟩,res⟩ := Localization.every_prime hp large.le
  exact Localization.PaperLocal.contradiction (givenMeasure h₁ h₂) arch hz dz res

#print axioms no_F1_F2_all_places
end ZeroPaper
