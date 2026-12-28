import FullProof
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical RealInnerProductSpace
noncomputable section
namespace RationalSections.Blocks
open LabelHeight Disc Motion Compactness

/- Lemma 4.5 (D4). The existing proof uses the residue-field
   bound only for the mass of units. The same proof works for q ≥ 2.
   The argument below specializes ScarceAverage, ScarcePairs, ScarceLines
   and UpperScarce to this weaker hypothesis, leaving those files intact. -/
section
variable {K : Type*} [NormedField K] [MeasurableSpace K] [BorelSpace K]
    [SecondCountableTopology K] (R : RingLaw K)
variable (χ : Line K → Fin 4) (hc : Measurable χ) (w : R.w ≤ 1/2)

include w in
theorem scarce_unit_mass_half : 1/2 ≤ R.V.real R.U := by
  unfold RingLaw.w at w
  rw [measureReal_compl R.unitSet,probReal_univ] at w
  linarith

include w in
theorem scarce_pair_mass_half :
    1/2 ≤ R.P.real {a : K × K | a.1 ∈ R.O ∧ a.2-a.1 ∈ R.U} := by
  have e : {a : K × K | a.1 ∈ R.O ∧ a.2-a.1 ∈ R.U} =ᵐ[R.P]
      (fun a => a.2-a.1) ⁻¹' R.U := by
    filter_upwards [R.first_mem] with a ha
    exact propext (and_iff_right ha)
  rw [measureReal_congr e,R.difference.measureReal_preimage R.unitSet.nullMeasurableSet]
  exact scarce_unit_mass_half R w

variable (d : ℝ)

include hc w in
theorem scarce_endpoints_bound_half :
    (R.P.prod R.P).real (scarce_endpoints R χ d) ≤
      2 * ∫ p, R.P.real (Prod.mk p ⁻¹' scarce_samples R χ d) ∂(R.P.prod R.P) := by
  have m : MeasurableSet {a : K × K | a.1 ∈ R.O ∧ a.2-a.1 ∈ R.U} :=
    (R.ringSet.preimage measurable_fst).inter
      (R.unitSet.preimage (measurable_snd.sub measurable_fst))
  exact scarce_average (scarce_samples_meas R χ hc d) m (scarce_pair_mass_half R w)
    measureReal_nonneg fun _ ha => (scarce_good_fiber R χ hc d ha.1 ha.2).ge

include hc w in
/-- The probability of a triple with the two prescribed scarce colors
    is controlled by the mean of the two line shares and the third plane share. -/
theorem scarceCost_le_half :
    scarceCost R χ d ≤ 2 * ∫ p, lineCost R χ p.1 (p.2-p.1) d ∂(R.P.prod R.P) := by
  rw [scarce_decompose]
  refine (mul_le_mul_of_nonneg_right (scarce_endpoints_bound_half R χ hc w d)
    (show 0 ≤ planeShare R χ 3 from measureReal_nonneg)).trans_eq ?_
  rw [mul_assoc,← integral_mul_const]
  congr 1
  exact integral_congr_ae (Eventually.of_forall (scarce_integrand R χ d))

end

section
variable {k K : Type*} [NormedField k] [NormedField K] [MeasurableSpace K]
    {U : Universe k} {S : Set (ColorSpace k)} {δ : k →+* K}
    (R : RingLaw K) (F : Readout U S δ) (p : Paint)
variable [BorelSpace K] [SecondCountableTopology K]

theorem scarce_to_lines_half (w : R.w ≤ 1/2) (θ : ℝ) (μ : Mass k) [SFinite μ] :
    (∫⁻ x, ENNReal.ofReal (scarceCost R (seenAs F p x) θ) ∂μ) ≤
      ENNReal.ofReal 2 * ∫⁻ a, ∫⁻ x, line_spending R F p θ x a ∂μ ∂(R.P.prod R.P) := by
  have m := measurable_line_spending R F p θ
  rw [← lintegral_lintegral_swap m.aemeasurable, ← lintegral_const_mul _ m.lintegral_prod_right]
  apply lintegral_mono
  intro x
  have mx : Measurable (seenAs F p x) := measurable_seenAs F p measurable_const measurable_id
  apply (ENNReal.ofReal_le_ofReal (scarceCost_le_half R _ mx w θ)).trans_eq
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
    ofReal_integral_eq_lintegral_ofReal (scarce_line_integrable R _ mx θ)]
  · rfl
  · apply Eventually.of_forall
    intro a
    change 0 ≤ lineCost R (seenAs F p x) a.1 (a.2-a.1) θ
    rw [← scarce_integrand]
    exact mul_nonneg measureReal_nonneg measureReal_nonneg

end

variable {k : Type*} [NormedField k]
    {I : Type*} [Fintype I] {K : I → Type*}
    [∀ i, NormedField (K i)] [∀ i, MeasurableSpace (K i)]
    (R : ∀ i, RingLaw (K i)) (δ : ∀ i, k →+* K i)
    {U : Universe k} {S : I → Set (ColorSpace k)}
    (F : ∀ i, Readout U (S i) (δ i)) (rules : ListRules δ F) (p : Paint)

variable [∀ i, BorelSpace (K i)] [∀ i, SecondCountableTopology (K i)]

include rules in
theorem scarce_list_upper_half (w : ∀ i, (R i).w ≤ 1/2) (θ : ℝ)
    (ht : 0 < θ) (ht' : θ ≤ 1/2) :
    ∑ i, ∫⁻ x in S i, ENNReal.ofReal (scarceCost (R i) (seenAs (F i) p x) θ) ∂U.μ ≤
      ENNReal.ofReal (32*θ) := by
  have := U.finite
  refine (Finset.sum_le_sum (fun i _ =>
    scarce_to_lines_half (R i) (F i) p (w i) θ (U.μ.restrict (S i)))).trans ?_
  rw [← Finset.mul_sum, show (32:ℝ)*θ = 2*(16*θ) by ring,
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine independent_lintegral_le (fun i => (R i).P.prod (R i).P)
    (fun i a => ∫⁻ x in S i, line_spending (R i) (F i) p θ x a ∂U.μ)
    (fun i => (measurable_line_spending (R i) (F i) p θ).lintegral_prod_left) ?_
  intro a
  exact line_list_upper R δ F rules p (fun i => (a i).1) (fun i => (a i).2 - (a i).1)
    θ ht ht'

#print axioms scarce_list_upper_half
end RationalSections.Blocks
