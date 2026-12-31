import ResidualProduct

/-! # Finite mixtures with common weights -/
open MeasureTheory Set Filter
open scoped Classical ENNReal
noncomputable section
namespace ConcreteF.TriEnergy.Residual

variable {I X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

/-- Finite mixture indexed by a law, with repetitions allowed. -/
def mixture (q : Law I) (μ : I → Measure X) : Measure X :=
  ∑ i : q.idx, ENNReal.ofReal (q.p i) • μ (q.point i)

instance mixture_probability (q : Law I) (μ : I → Measure X)
    [∀ i, IsProbabilityMeasure (μ i)] : IsProbabilityMeasure (mixture q μ) := by
  constructor
  simp only [mixture, Measure.finsetSum_apply, Measure.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => q.valid.nn i),q.valid.total,
    ENNReal.ofReal_one]

theorem integral_mixture (q : Law I) (μ : I → Measure X) [∀ i, IsProbabilityMeasure (μ i)]
    {f : X → ℝ} (hf : Measurable f) (fb : ∀ x, |f x| ≤ 1) :
    (∫ x, f x ∂mixture q μ) = q.eval (fun i => ∫ x, f x ∂μ i) := by
  have fi (i : q.idx) (_hi : i ∈ Finset.univ) :
      Integrable f (ENNReal.ofReal (q.p i) • μ (q.point i)) :=
    (TV.integrable (μ := μ (q.point i)) hf fb).smul_measure ENNReal.ofReal_ne_top
  rw [mixture, integral_finsetSum_measure fi]
  unfold Law.eval ConcreteF.Final.wgt
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_smul_measure, ENNReal.toReal_ofReal (q.valid.nn i), smul_eq_mul]
  rfl

theorem TV.mixture {q : Law I} {μ ν : I → Measure X}
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    {e : I → ℝ} (close : ∀ i, TV (e i) (μ i) (ν i)) :
    TV (q.eval e) (Residual.mixture q μ) (Residual.mixture q ν) := by
  intro f hf fb
  rw [integral_mixture q μ hf fb, integral_mixture q ν hf fb, ←Law.sub]
  exact (q.abs_le _).trans (q.mono (fun i => close i f hf fb))

/-- A common law comparing two finite mixtures loses at most the largest
component error. -/
theorem TV.mixture_const (q : Law I) {μ ν : I → Measure X}
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    {e : ℝ} (close : ∀ i, TV e (μ i) (ν i)) :
    TV e (Residual.mixture q μ) (Residual.mixture q ν) := by
  have h := TV.mixture (q := q) (e := fun _ => e) close
  rwa [q.const] at h

#print axioms TV.mixture
end ConcreteF.TriEnergy.Residual
