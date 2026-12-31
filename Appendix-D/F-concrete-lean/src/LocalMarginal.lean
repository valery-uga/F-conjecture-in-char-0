import LocalMass

/-!
# Finite measures and finite restrictions

A decomposition on S only supplies a local height law. This file builds the
actual finite measure and adapts the marginal identities of FullProof.lean
to that setting. The finite-mass properties do not require a height law.
-/

open Set TopologicalSpace Filter MeasureTheory
open scoped Classical ENNReal
open RationalSections.Rooted RationalSections.LabelHeight RationalSections.Compactness
noncomputable section
namespace ConcreteF

variable {k : Type*} [Field k] {S : Finset (RatFunc k)}

/-- The finite coordinate test is measurable even for an uncountable label space. -/
theorem anchor_measurable {L : Type*} (t : Finset L) :
    MeasurableSet (anchor t : Set (Space L)) := by
  have hm : Measurable (fun x : Space L => x.val ∘ (Subtype.val : ↥t → L)) :=
    measurable_pi_lambda _ fun i => (measurable_pi_apply _).comp measurable_subtype_coe
  let A : Set (↥t → Fin 4) := {c | seen Finset.univ c}
  have hu : Finset.univ.image (Subtype.val : ↥t → L) = t := by ext; simp
  convert hm (Set.toFinite A).measurableSet using 1
  ext x
  change x ∈ (anchor t : Set _) ↔ seen Finset.univ (x.val ∘ (Subtype.val : ↥t → L))
  rw [← seen_labels, hu]

/-- Realize a proposed F-decomposition by a finite atomic measure. -/
theorem mass_of_decomposed (hd : decomposed S) :
    ∃ μ : Mass k, IsFiniteMeasure μ ∧ CorrectOn μ S := by
  obtain ⟨n, c, w, hw, h⟩ := finite_input hd
  let μ : Mass k := ∑ i, (ENNReal.ofReal (w i)) • Measure.dirac (c i)
  refine ⟨μ, ?_, ?_⟩
  · constructor
    unfold μ
    rw [Measure.finsetSum_apply]
    apply ENNReal.sum_lt_top.mpr
    intro i _
    simpa only [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
      using (ENNReal.ofReal_lt_top (r := w i))
  intro t ht
  unfold μ
  rw [← h t ht, atomic, Measure.finsetSum_apply,
    ENNReal.ofReal_sum_of_nonneg (fun i _ => by split <;> simp [hw])]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ (anchor_measurable t)]
  by_cases hi : c i ∈ anchor t
  · rw [indicator_of_mem hi, if_pos hi, Pi.one_apply, mul_one]
  · rw [indicator_of_notMem hi, if_neg hi, ENNReal.ofReal_zero, mul_zero]

variable {μ : Mass k} [IsFiniteMeasure μ] {I : Type*} [Fintype I] (l : I → RatFunc k)

theorem observed_positive :
    ∀ᵐ x ∂μ, ∀ c : Swatch I, x ∈ cylinderSet l c → 0 < weight μ l c := by
  apply ae_all_iff.mpr
  intro c
  by_cases hp : 0 < weight μ l c
  · exact Eventually.of_forall fun _ _ => hp
  have hz : μ (cylinderSet l c) = 0 := by
    by_contra n
    exact hp (lt_of_le_of_ne measureReal_nonneg
      ((measureReal_ne_zero_iff (measure_ne_top μ _)).mpr n).symm)
  apply ae_iff.mpr
  refine measure_mono_null (fun x hx => ?_) hz
  by_contra g
  exact hx fun hx' => (g hx').elim

theorem outcome_mass [DecidableEq I] (P : Swatch I → Prop) [DecidablePred P] :
    μ (outcome l P) ≠ ∞ ∧
    μ.real (outcome l P) = ∑ c : Swatch I, if P c then weight μ l c else 0 := by
  let s := Finset.univ.filter P
  have eq : outcome l P = ⋃ c ∈ s, cylinderSet l c := by
    ext x
    simp only [outcome,mem_ofPred_eq,mem_iUnion,s,Finset.mem_filter,Finset.mem_univ,true_and]
    exact exists_congr fun _ => ⟨fun h => ⟨h.2,h.1⟩,fun ⟨a,b⟩ => ⟨b,a⟩⟩
  rw [eq]
  constructor
  · exact (measure_biUnion_lt_top s.finite_toSet fun p _ => lt_top_iff_ne_top.mpr
      (measure_ne_top μ _)).ne
  rw [measureReal_biUnion_finset (fun _ _ _ _ he => separated l he)
    (fun c _ => cylinders l c) (fun c _ => measure_ne_top μ _)]
  exact Finset.sum_filter P (fun p => weight μ l p)

/-- Height identity for any finite list whose readings belong to S. -/
theorem heights [DecidableEq I] (h : CorrectOn μ S) (hl : ∀ i, l i ∈ S) (t : Finset I) :
    ∑ c : Swatch I, weight μ l c * observed (block c) t = H (t.image l) := by
  have he : outcome l (fun c => seen t c.val) = anchor (t.image l) := by
    ext x
    rw [seen_labels]
    constructor
    · rintro ⟨c,hc,e⟩
      change x.val ∘ l = c.val at hc
      rwa [hc]
    intro hx
    exact ⟨⟨_,seen_proper hx⟩,rfl,hx⟩
  have hs := (outcome_mass (μ := μ) l (fun c => seen t c.val)).2
  have ht : t.image l ⊆ S := by
    intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    exact hl i
  rw [he, h.real ht] at hs
  rw [hs]
  apply Finset.sum_congr rfl
  intro c _
  rw [observed_eq,mul_ite,mul_one,mul_zero]

theorem polynomial_marginal [DecidableEq I] {P : I → Polynomial k} {t : Finset I} {r : ℝ}
    (h : CorrectOn μ S) (hl : ∀ i, polynomials P i ∈ S)
    (e : Graph.IsHeight P t r) :
    Graph.IsHeight P t
      (∑ c : Swatch I, weight μ (polynomials P) c * observed (block c) t) := by
  rw [heights _ h hl,polynomial_list e]
  exact e


#print axioms mass_of_decomposed
#print axioms polynomial_marginal
end ConcreteF
