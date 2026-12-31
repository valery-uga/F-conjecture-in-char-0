import LocalMarginal

/-!
# Incidence rules on a prescribed finite list

We localize the four-point and line arguments of FullProof. The only
height tests used below have at most four labels. The almost-everywhere
statements are simultaneous on the given finite list. They do not
require the coefficient field to be countable.
-/
open Set MeasureTheory Filter
open scoped Classical ENNReal
open RationalSections RationalSections.Compactness RationalSections.LabelHeight
noncomputable section
namespace ConcreteF
variable {k : Type*} [Field k] {μ : Mass k} {S : Finset (RatFunc k)}

/-- Cross-ratio rule when all four entries are in S. -/
def QuartetsOn (S : Finset (RatFunc k)) (χ : RatFunc k → Fin 4) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, ∀ z ∈ S, ∀ p ∈ S, ∀ c : k,
    (p-i)*(z-j) = RatFunc.C c*(p-j)*(z-i) →
    χ i ≠ χ j → χ i ≠ χ z → χ j ≠ χ z →
      χ p = χ i ∨ χ p = χ j ∨ χ p = χ z

/-- Tricoloring rule when the three entries of an affine line are in S. -/
def LinesOn (S : Finset (RatFunc k)) (χ : RatFunc k → Fin 4) : Prop :=
  ∀ (y v : RatFunc k) (a b c : k),
    y + RatFunc.C a * v ∈ S → y + RatFunc.C b * v ∈ S → y + RatFunc.C c * v ∈ S →
    χ (y + RatFunc.C a * v) = 1 → χ (y + RatFunc.C b * v) = 2 →
    χ (y + RatFunc.C c * v) = 3 → False

theorem measurable_paint {L : Type*} (p : Paint) :
    Measurable (paint (L := L) p) := by
  apply Measurable.subtype_mk
  exact measurable_pi_lambda _ fun i => (measurable_of_finite p.val).comp
    ((measurable_pi_apply i).comp measurable_subtype_coe)

namespace CorrectOn

theorem recolor (h : CorrectOn μ S) (p : Paint) : CorrectOn (μ.map (paint p)) S := by
  intro t ht
  rw [Measure.map_apply (measurable_paint p) (anchor_measurable t)]
  have eq : (paint p) ⁻¹' (anchor t : Set (Space (RatFunc k))) = anchor t := by
    ext x
    exact paint_iff p t x.val
  rw [eq, h t ht]

theorem read (h : CorrectOn μ S) {t : Finset (RatFunc k)} (ht : t ⊆ S) :
    Integrable (testSet t) μ ∧ (∫ x, testSet t x ∂μ) = H t := by
  have hm := anchor_measurable t
  unfold testSet
  constructor
  · apply (integrable_indicator_iff hm).mpr
    exact integrableOn_const (by rw [h t ht]; exact ENNReal.ofReal_ne_top)
  rw [integral_indicator hm,setIntegral_const,smul_eq_mul,mul_one,h.real ht]

theorem no_four (h : CorrectOn μ S) {o a b p : RatFunc k}
    (ho : o ∈ S) (ha : a ∈ S) (hb : b ∈ S) (hp : p ∈ S)
    (ineq : H {o,a,b} + H {o,a,p} + H {o,b,p} + H {a,b,p} ≤ 2 * H {o,a,b,p}) :
    ∀ᵐ x ∂μ, ({x.val o,x.val a,x.val b,x.val p} : Finset (Fin 4)) ≠ Finset.univ := by
  obtain ⟨i,hi⟩ := h.read (t := {o,a,b})
    (Finset.insert_subset ho (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)))
  obtain ⟨j,hj⟩ := h.read (t := {o,a,p})
    (Finset.insert_subset ho (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hp)))
  obtain ⟨l,hl⟩ := h.read (t := {o,b,p})
    (Finset.insert_subset ho (Finset.insert_subset hb (Finset.singleton_subset_iff.mpr hp)))
  obtain ⟨m,hm⟩ := h.read (t := {a,b,p})
    (Finset.insert_subset ha (Finset.insert_subset hb (Finset.singleton_subset_iff.mpr hp)))
  obtain ⟨r,hr⟩ := h.read (t := {o,a,b,p})
    (Finset.insert_subset ho (Finset.insert_subset ha (Finset.insert_subset hb (Finset.singleton_subset_iff.mpr hp))))
  have nn : 0 ≤ allFour o a b p := by
    intro x
    rw [Pi.zero_apply,allFour_eq]
    split <;> norm_num
  have hg : Integrable (allFour o a b p) μ :=
    (((i.add j).add l).add m).sub (r.const_mul 2)
  have le : (∫ x, allFour o a b p x ∂μ) ≤ 0 := by
    unfold allFour
    erw [integral_sub (((i.add j).add l).add m) (r.const_mul 2),
      integral_add ((i.add j).add l) m,integral_add (i.add j) l,integral_add i j,
      integral_const_mul,hi,hj,hl,hm,hr]
    exact sub_nonpos.mpr ineq
  have he := (integral_eq_zero_iff_of_nonneg nn hg).mp (le.antisymm (integral_nonneg nn))
  filter_upwards [he] with x hx
  intro e
  rw [Pi.zero_apply,allFour_eq,if_pos e] at hx
  exact one_ne_zero hx

theorem quartets (h : CorrectOn μ S) : ∀ᵐ x ∂μ, QuartetsOn S x.val := by
  have count := S.finite_toSet.countable
  unfold QuartetsOn
  refine (ae_ball_iff count).mpr fun o mo => (ae_ball_iff count).mpr fun a ma =>
    (ae_ball_iff count).mpr fun b mb => (ae_ball_iff count).mpr fun p mp => ?_
  by_cases he : ∃ c : k, (p-o)*(b-a) = RatFunc.C c*(p-a)*(b-o)
  case neg => exact Eventually.of_forall fun _ c e => (he ⟨c,e⟩).elim
  obtain ⟨c,he⟩ := he
  by_cases ha : a = o
  · subst a
    exact Eventually.of_forall fun _ _ _ e => (e rfl).elim
  by_cases hb : b = o
  · subst b
    exact Eventually.of_forall fun _ _ _ _ e => (e rfl).elim
  by_cases hp : p = o
  · subst p
    exact Eventually.of_forall fun _ _ _ _ _ _ => Or.inl rfl
  by_cases hab : a = b
  · subst a
    exact Eventually.of_forall fun _ _ _ _ _ e => (e rfl).elim
  by_cases hpb : p = b
  · subst p
    exact Eventually.of_forall fun _ _ _ _ _ _ => Or.inr (Or.inr rfl)
  obtain ⟨s,s0,s1,hh⟩ := inverse_form ha hb hp hab hpb he
  have ht := Chart.inequality s0 s1 (sub_ne_zero.mpr ha) (sub_ne_zero.mpr hb)
    (sub_ne_zero.mpr hp) hab hh
  filter_upwards [h.no_four mo ma mb mp ht] with x hx
  exact fun _ _ => fourth_label _ _ _ _ hx

theorem height_zero (h : CorrectOn μ S) :
    ∀ᵐ x ∂μ, ∀ i ∈ S, ∀ j ∈ S, ∀ l ∈ S, H {i,j,l} = 0 →
      x.val i = 1 → x.val j = 2 → x.val l = 3 → False := by
  have count := S.finite_toSet.countable
  refine (ae_ball_iff count).mpr fun i hi => (ae_ball_iff count).mpr fun j hj =>
    (ae_ball_iff count).mpr fun l hl => ?_
  by_cases hz : H {i,j,l} = 0
  case neg => exact Eventually.of_forall fun _ he => (hz he).elim
  have he := h {i,j,l}
    (Finset.insert_subset hi (Finset.insert_subset hj (Finset.singleton_subset_iff.mpr hl)))
  rw [hz,ENNReal.ofReal_zero] at he
  apply ae_iff.mpr
  refine measure_mono_null (fun x hx => ?_) he
  by_contra hc0
  apply hx
  intro _ ha hb hc
  apply hc0
  change seen _ _
  rw [seen_image]
  simp only [Finset.coe_insert,Finset.coe_singleton,image_insert_eq,image_singleton,ha,hb,hc]

theorem lines (h : CorrectOn μ S) : ∀ᵐ x ∂μ, LinesOn S x.val := by
  filter_upwards [h.height_zero] with x hx
  exact fun y v a b c ha hb hc => hx _ ha _ hb _ hc (on_line y v a b c)

end CorrectOn

#print axioms CorrectOn.quartets
#print axioms CorrectOn.lines
end ConcreteF
