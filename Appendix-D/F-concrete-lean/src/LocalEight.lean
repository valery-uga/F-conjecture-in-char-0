import LocalEightRules

/-!
# The forbidden eight readings on the nine prescribed marks

The proof uses only the three indicated cross-ratios and the height
equations on the seven-point sublist indexed by the vertices and edges
of the complete graph model. The three cross-ratios all use the same
extra point. Every permutation of the three nonroot colors is allowed.
-/
open Set MeasureTheory Filter
open scoped Classical ENNReal
open RationalSections RationalSections.Compactness RationalSections.LabelHeight
open RationalSections.Rooted RationalSections.Rooted.Graph
noncomputable section
namespace ConcreteF

variable {k : Type*} [Field k] {μ : Mass k} {S : Finset (RatFunc k)}
    {o u v : RatFunc k} {l m r : k}

/-- The labels in the two-ray test, including the ninth auxiliary mark. -/
structure StarIn (S : Finset (RatFunc k)) (o u v : RatFunc k) (l m r : k) : Prop where
  center : o ∈ S
  extra : o + pivot u v ∈ S
  first : o + RatFunc.C l * u ∈ S
  second : o + (1 - RatFunc.C l) * v ∈ S
  third : o + RatFunc.C m * u ∈ S
  fourth : o + (1 - RatFunc.C m) * v ∈ S
  fifth : o + RatFunc.C r * u ∈ S
  sixth : o + (1 - RatFunc.C r) * v ∈ S
  corner : o + (RatFunc.C l * RatFunc.C m * u +
    (1-RatFunc.C l) * (1-RatFunc.C m) * v) ∈ S

theorem StarIn.edge_mem (h : StarIn S o u v l m r) (hs : u+v ≠ 0) :
    ∀ i, edgeList o l m u v i ∈ S := by
  intro i
  unfold edgeList
  rw [change_eq _ _ _ _ _ hs]
  fin_cases i <;>
    simp (config := { decide := true }) [chartList,h.center,h.extra,h.first,h.second,
      h.third,h.fourth,h.corner]

theorem QuartetsOn.pivot_at {χ : RatFunc k → Fin 4} (h : QuartetsOn S χ)
    (ho : o ∈ S) (hp : o+pivot u v ∈ S) {s : k} (hs : s ≠ 1)
    (ha : o+RatFunc.C s*u ∈ S) (hb : o+(1-RatFunc.C s)*v ∈ S)
    (huv : u+v ≠ 0) :
    χ o ≠ χ (o+RatFunc.C s*u) → χ o ≠ χ (o+(1-RatFunc.C s)*v) →
    χ (o+RatFunc.C s*u) ≠ χ (o+(1-RatFunc.C s)*v) →
    χ (o+pivot u v) = χ o ∨ χ (o+pivot u v) = χ (o+RatFunc.C s*u) ∨
    χ (o+pivot u v) = χ (o+(1-RatFunc.C s)*v) := by
  apply h o ho _ ha _ hb _ hp ((1-s)⁻¹)
  have c : (1 : RatFunc k) - RatFunc.C s ≠ 0 := by
    rw [← map_one RatFunc.C,← map_sub]
    exact (map_ne_zero _).mpr (sub_ne_zero.mpr hs.symm)
  rw [map_inv₀,map_sub,map_one]
  unfold pivot
  field_simp
  ring

theorem QuartetsOn.star_color {χ : RatFunc k → Fin 4} (h : QuartetsOn S χ)
    (labels : StarIn S o u v l m r) (huv : u+v ≠ 0)
    (l1 : l ≠ 1) (m1 : m ≠ 1) (r1 : r ≠ 1)
    (e : eight χ o u v l m r) : χ (o+pivot u v) = 1 := by
  have al := h.pivot_at labels.center labels.extra l1 labels.first labels.second huv
  have am := h.pivot_at labels.center labels.extra m1 labels.third labels.fourth huv
  have ar := h.pivot_at labels.center labels.extra r1 labels.fifth labels.sixth huv
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,_⟩ := e
  simp only [h0,h1,h2,h3,h4,h5,h6] at al am ar
  omega

namespace CorrectOn
variable [IsFiniteMeasure μ]

theorem edge_heights (h : CorrectOn μ S) (labels : StarIn S o u v l m r)
    (huv : u+v ≠ 0) (hz : parameter (v/(u+v))) (inj : Function.Injective (vertices l m))
    (T : Finset M) (ht : 4 ≤ T.card) :
    IsHeight (label (vertices l m)) T
      (∑ c : Swatch M, weight μ (edgeList o l m u v) c * observed (block c) T) := by
  have eq := same_degree hz (label (vertices l m)) huv (o+pivot u v) T
  have he := polynomial_height (vertices l m) inj T ht
  rw [ConcreteF.heights _ h (labels.edge_mem huv)]
  unfold edgeList Rooted.change
  simp only [← add_assoc]
  rw [eq]
  change IsHeight _ _ (H (T.image (polynomials (label (vertices l m)))))
  rw [polynomial_list he]
  exact he

/-- No positive color assignment has the pattern (4.1). -/
theorem eight_identity (h : CorrectOn μ S) (labels : StarIn S o u v l m r)
    (huv : u+v ≠ 0) (hz : parameter (v/(u+v)))
    (l0 : l ≠ 0) (l1 : l ≠ 1) (m0 : m ≠ 0) (m1 : m ≠ 1)
    (lm : l ≠ m) (r1 : r ≠ 1) :
    ∀ᵐ x ∂μ, ¬eight x.val o u v l m r := by
  let j := edgeList o l m u v
  filter_upwards [h.quartets,ConcreteF.observed_positive (μ := μ) j] with x hq hs
  intro he
  let c : Swatch M := ⟨x.val ∘ j,eight_proper huv he⟩
  have hc : records (block c) ((fun a => x.val (o+a)) ∘ Rooted.change RatFunc.C l m u v) :=
    ⟨fun _ => part_at,fun _ => part_at,fun _ => part_at⟩
  have cp := hq.star_color labels huv l1 m1 r1 he
  obtain ⟨h0,h1,h2,h3,h4,_,_,h7⟩ := he
  obtain ⟨hi,hj,hk⟩ := recorded_parts RatFunc.C l m u v huv (fun a => x.val (o+a))
    (block c) hc cp (by simpa using h0) h1 h2 h3 h4 h7
  apply (hs c rfl).ne'
  have inj := vertices_inj l m l0 l1 m0 m1 lm
  apply Rooted.Graph.forbidden (vertices l m) inj (weight μ j) block
    (fun _ => measureReal_nonneg) (h.edge_heights labels huv hz inj) c
  · rw [hi]; decide +kernel
  · rw [hj]; decide +kernel
  · rw [hk]; decide +kernel
  · rw [hi]; decide +kernel

/-- The same exclusion for all namings of the active colors. -/
theorem forbidden_eight (h : CorrectOn μ S) (labels : StarIn S o u v l m r)
    (huv : u+v ≠ 0) (hz : parameter (v/(u+v)))
    (l0 : l ≠ 0) (l1 : l ≠ 1) (m0 : m ≠ 0) (m1 : m ≠ 1)
    (lm : l ≠ m) (r1 : r ≠ 1) :
    ∀ᵐ x ∂μ, ∀ p : Paint, ¬eight (p.val ∘ x.val) o u v l m r := by
  apply ae_all_iff.mpr
  intro p
  exact ae_of_ae_map (measurable_paint p).aemeasurable
    ((h.recolor p).eight_identity labels huv hz l0 l1 m0 m1 lm r1)

end CorrectOn

#print axioms CorrectOn.edge_heights
#print axioms CorrectOn.eight_identity
#print axioms CorrectOn.forbidden_eight
end ConcreteF
