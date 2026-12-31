import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Testing the variation of products of probability laws

We use the dual convention with test functions in [-1,1]. This is
the L¹ convention for densities, so an exceptional set of mass e
can cost 2e.
-/
open MeasureTheory Set Filter
open scoped Classical ENNReal
noncomputable section
namespace ConcreteF.TriEnergy.Residual

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Total variation tested by bounded real functions. -/
def TV (ε : ℝ) (μ ν : Measure X) : Prop :=
  ∀ f : X → ℝ, Measurable f → (∀ x, |f x| ≤ 1) →
    |(∫ x, f x ∂μ) - (∫ x, f x ∂ν)| ≤ ε

namespace TV

variable {μ μ' ν : Measure X} {ρ ρ' : Measure Y} {ε δ : ℝ}

theorem refl (μ : Measure X) : TV 0 μ μ := by
  intro f _ _
  rw [sub_self, abs_zero]

theorem symm (h : TV ε μ ν) : TV ε ν μ := by
  intro f hf b
  rw [abs_sub_comm]
  exact h f hf b

theorem mono (h : TV ε μ ν) (le : ε ≤ δ) : TV δ μ ν :=
  fun f hf b => (h f hf b).trans le

theorem trans (h : TV ε μ ν) (g : TV δ ν μ') : TV (ε+δ) μ μ' := by
  intro f hf b
  exact (abs_sub_le _ _ _).trans (add_le_add (h f hf b) (g f hf b))

theorem map (h : TV ε μ ν) {F : X → Y} (hm : Measurable F) :
    TV ε (μ.map F) (ν.map F) := by
  intro f hf b
  rw [integral_map hm.aemeasurable hf.aestronglyMeasurable,
      integral_map hm.aemeasurable hf.aestronglyMeasurable]
  exact h (f ∘ F) (hf.comp hm) (fun x => b _)

theorem left_equiv (e : X ≃ᵐ Y) (hm : MeasurePreserving e μ ρ)
    (hn : MeasurePreserving e ν ρ') (h : TV ε ρ ρ') : TV ε μ ν := by
  have v := h.map e.symm.measurable
  rwa [hm.symm.map_eq, hn.symm.map_eq] at v

theorem bound {μ : Measure X} [IsProbabilityMeasure μ] {f : X → ℝ}
    {d : ℝ} (hf : ∀ᵐ x ∂μ, |f x| ≤ d) : |∫ x, f x ∂μ| ≤ d := by
  have v := norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := d)
    (by simpa only [Real.norm_eq_abs] using hf)
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using v

theorem integrable {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ}
    (hf : Measurable f) (b : ∀ x, |f x| ≤ 1) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable 1
    (Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs] using b x))

theorem prod_left (h : TV ε μ μ') (ρ : Measure Y) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure μ'] [IsProbabilityMeasure ρ] : TV ε (μ.prod ρ) (μ'.prod ρ) := by
  intro f hf b
  rw [integral_prod f (integrable hf b),integral_prod f (integrable hf b)]
  apply h
  · exact (hf.stronglyMeasurable.integral_prod_right (f := fun x y => f (x,y)) (ν := ρ)).measurable
  · exact fun x => bound (Eventually.of_forall (fun y => b (x,y)))

theorem prod_right (h : TV δ ρ ρ') (μ : Measure X) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ'] : TV δ (μ.prod ρ) (μ.prod ρ') := by
  intro f hf b
  rw [integral_prod_symm f (integrable hf b),integral_prod_symm f (integrable hf b)]
  apply h
  · exact (hf.stronglyMeasurable.integral_prod_left (f := fun x y => f (x,y)) (μ := μ)).measurable
  · exact fun y => bound (Eventually.of_forall (fun x => b (x,y)))

theorem prod (h : TV ε μ μ') (g : TV δ ρ ρ') [IsProbabilityMeasure μ]
    [IsProbabilityMeasure μ'] [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ'] :
    TV (ε+δ) (μ.prod ρ) (μ'.prod ρ') :=
  (h.prod_left ρ).trans (g.prod_right μ')

end TV

#print axioms TV.prod
end ConcreteF.TriEnergy.Residual
