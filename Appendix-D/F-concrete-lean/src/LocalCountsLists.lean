import LocalCounts

/-!
# Finite sampling, allowing repeated labels

Measure bounds for tricolor events on the actual rational functions.
Only inclusion of the queried labels is needed. These estimates apply
after collapsing repeated labels and so allow degenerate samples.
-/

open Set TopologicalSpace Filter MeasureTheory
open scoped Classical ENNReal
open RationalSections.Rooted RationalSections.LabelHeight RationalSections.Compactness
noncomputable section
namespace ConcreteF

variable {k : Type*} [Field k] {μ : Mass k} {S t : Finset (RatFunc k)}
variable {I : Type*} [Fintype I]

/-- An occurrence of all three nonroot colors. The root color is also allowed. -/
def three (t : Finset (RatFunc k)) : Set (ColorSpace k) :=
  {x | tricolor x (t : Set (RatFunc k))}

theorem mem_three {x : ColorSpace k} :
    x ∈ three t ↔ (∃ a ∈ t, x.val a = 1) ∧ (∃ b ∈ t, x.val b = 2) ∧ (∃ c ∈ t, x.val c = 3) := by
  refine ⟨fun h => ⟨h 1 (by decide), h 2 (by decide), h 3 (by decide)⟩, ?_⟩
  intro h i hi
  fin_cases i
  · contradiction
  · exact h.1
  · exact h.2.1
  · exact h.2.2

theorem three_as_subtype (t : Finset (RatFunc k)) :
    three t = {x : ColorSpace k | usesThree (x.val ∘ (Subtype.val : ↥t → RatFunc k))} := by
  ext x
  rw [mem_three]
  simp [usesThree]

theorem three_as_image (l : I → RatFunc k) :
    three (Finset.univ.image l) = {x : ColorSpace k | usesThree (x.val ∘ l)} := by
  ext x
  rw [mem_three]
  simp [usesThree]

theorem three_measurable (t : Finset (RatFunc k)) : MeasurableSet (three t) := by
  rw [three_as_subtype]
  have hm : Measurable (fun x : Space (RatFunc k) => x.val ∘ (Subtype.val : ↥t → RatFunc k)) :=
    measurable_pi_lambda _ fun i => (measurable_pi_apply _).comp measurable_subtype_coe
  exact hm (Set.toFinite {c : ↥t → Fin 4 | usesThree c}).measurableSet

theorem three_eq_anchor (hn : t.card ≤ 3) :
    three t = (anchor t : Set (ColorSpace k)) := by
  ext x
  rw [mem_three]
  change _ ↔ seen t x.val
  rw [seen_image, ← Finset.coe_image]
  have hh : ({1,2,3} : Set (Fin 4)) = ↑({1,2,3} : Finset (Fin 4)) := by simp
  rw [hh, Finset.coe_inj]
  constructor
  · intro hx
    have inc : ({1,2,3} : Finset (Fin 4)) ⊆ t.image x.val := by
      simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff,Finset.mem_image]
      exact hx
    exact (Finset.eq_of_subset_of_card_le inc (Finset.card_image_le.trans (hn.trans (by decide)))).symm
  intro he
  have inc : ({1,2,3} : Finset (Fin 4)) ⊆ t.image x.val := he ▸ Finset.Subset.refl _
  simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff,Finset.mem_image] at inc
  exact inc

theorem triangle_mass (h : CorrectOn μ S) (ht : t ⊆ S) (hn : t.card ≤ 3) :
    μ.real (three t) = H t := by
  rw [three_eq_anchor hn, h.real ht]

theorem triangle_list (h : CorrectOn μ S) (l : I → RatFunc k)
    (hl : ∀ i, l i ∈ S) (p : inPlane l) (hn : Fintype.card I ≤ 3) :
    μ.real {x | usesThree (x.val ∘ l)} ≤ 1 := by
  rw [← three_as_image, triangle_mass h]
  · unfold H
    exact_mod_cast p.le Finset.univ
  · intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact hl i
  · exact Finset.card_image_le.trans (Finset.card_univ.le.trans hn)

variable [IsFiniteMeasure μ]

theorem three_plane (h : CorrectOn μ S) (ht : t ⊆ S)
    (p : inPlane (fun i : ↥t => i.val)) :
    μ.real (three t) ≤ (t.card : ℝ)^2 / 2 := by
  rw [three_as_subtype]
  simpa only [Fintype.card_coe] using
    (plane_bound_real h (fun i : ↥t => ht i.property) Subtype.val_injective p)

theorem plane_list (h : CorrectOn μ S) (l : I → RatFunc k)
    (hl : ∀ i, l i ∈ S) (p : inPlane l) :
    μ.real {x | usesThree (x.val ∘ l)} ≤ (Fintype.card I : ℝ)^2 / 2 := by
  rw [← three_as_image]
  apply le_trans (three_plane h _ _)
  · have hn := (Finset.card_image_le (s := Finset.univ) (f := l)).trans Finset.card_univ.le
    gcongr
  · intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact hl i
  · obtain ⟨o, u, hu, hp⟩ := p
    refine ⟨o, u, hu, ?_⟩
    rintro ⟨a, ha⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact hp i

theorem line_zero (h : CorrectOn μ S) (ht : t ⊆ S)
    {o u : RatFunc k} (htl : ∀ i ∈ t, runs o u i) :
    μ.real (three t) = 0 := by
  rw [three_as_subtype, (mass_of_list (μ := μ) _).2]
  apply Finset.sum_eq_zero
  intro c _
  obtain ⟨r, hr⟩ := proper_seen c
  have sub : r.image (Subtype.val : ↥t → RatFunc k) ⊆ S := by
    intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact ht i.property
  have bound : cylinderSet (Subtype.val : ↥t → RatFunc k) c ⊆
      (anchor (r.image Subtype.val) : Set (ColorSpace k)) := by
    intro x hx
    rw [seen_labels]
    change x.val ∘ Subtype.val = c.val at hx
    rwa [hx]
  have he : height (r.image (Subtype.val : ↥t → RatFunc k)) = 0 := by
    apply vanishing (o := o) (u := u)
    intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact htl _ i.property
  have hz := (h _ sub).trans (show ENNReal.ofReal (H (r.image Subtype.val)) = 0 by simp [H,he])
  simp [weight,Measure.real_def,measure_mono_null bound hz]

theorem three_outsider (h : CorrectOn μ S) {z o u : RatFunc k}
    (ht : insert z t ⊆ S) (p : inPlane (fun i : ↥(insert z t) => i.val))
    (htl : ∀ i ∈ t, runs o u i) (hz : ¬runs o u z) (hn : t.Nonempty) :
    μ.real (three (insert z t)) = (t.card : ℝ) - 1 := by
  let l : ↥(insert z t) → RatFunc k := Subtype.val
  have hz' : z ∉ t := fun he => hz (htl _ he)
  have cut_eq : (cut l o u).image l = t := by
    ext a
    constructor
    · intro ha
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
      have hor := (in_cut l).mp hi
      exact (Finset.mem_insert.mp i.property).resolve_left (fun eq => hz (eq ▸ hor))
    intro ha
    exact Finset.mem_image.mpr ⟨⟨a,Finset.mem_insert_of_mem ha⟩,(in_cut l).mpr (htl _ ha),rfl⟩
  have n : (cut l o u).card = t.card :=
    (Finset.card_image_of_injective _ Subtype.val_injective).symm.trans (congrArg _ cut_eq)
  rw [three_as_subtype]
  rw [outsider h (fun i : ↥(insert z t) => ht i.property) Subtype.val_injective p o u]
  · rw [show (cut _ o u).card = t.card from n]
  · rw [Fintype.card_coe,Finset.card_insert_of_notMem hz', show (cut _ o u).card = t.card from n]
  · exact Finset.card_pos.mp (n.symm ▸ Finset.card_pos.mpr hn)

theorem line_insert_bound (h : CorrectOn μ S) {z o u : RatFunc k}
    (ht : insert z t ⊆ S) (p : inPlane (fun i : ↥(insert z t) => i.val))
    (htl : ∀ i ∈ t, runs o u i) :
    μ.real (three (insert z t)) ≤ t.card := by
  by_cases hz : runs o u z
  · rw [line_zero h ht (o := o) (u := u) (fun i hi => by
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hz
      exact htl _ hi)]
    positivity
  rcases t.eq_empty_or_nonempty with he|hn
  · subst t
    rw [triangle_mass h ht (by simp),empty_height (by simp)]
    simp
  rw [three_outsider h ht p htl hz hn]
  simp

#print axioms triangle_list
#print axioms plane_list
#print axioms three_outsider
#print axioms line_insert_bound
end ConcreteF
