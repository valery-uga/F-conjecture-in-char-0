import LocalEightTransfer
import LocalCountsLists

/-!
# Finite arrays and the local height law

The rows of an array need not be distinct, normalized, or even use all
three active colors. Removing rows missing an active color has no effect
on any height equation or any of the tricoloring tests.
-/
open Set Filter MeasureTheory
open scoped Classical ENNReal
open RationalSections RationalSections.LabelHeight RationalSections.Compactness
noncomputable section
namespace ConcreteF.Final

variable {k I J : Type*} [Field k] [Fintype I]
    {S : Finset (RatFunc k)} {wt : I → ℝ} {χ : I → RatFunc k → Fin 4}

def ArrayLaw (S : Finset (RatFunc k)) (wt : I → ℝ) (χ : I → RatFunc k → Fin 4) : Prop :=
  ∀ t : Finset (RatFunc k), t ⊆ S → mass wt (fun i => seen t (χ i)) = H t

def arrayMass (wt : I → ℝ) (χ : I → RatFunc k → Fin 4) : Mass k :=
  ∑ i, if h : ∃ t, seen t (χ i) then ENNReal.ofReal (wt i) •
    Measure.dirac (⟨χ i,h⟩ : ColorSpace k) else 0

instance arrayMass_finite : IsFiniteMeasure (arrayMass wt χ) := by
  constructor
  rw [arrayMass, Measure.finsetSum_apply]
  apply ENNReal.sum_lt_top.mpr
  intro i _
  split
  · simpa only [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
      using (ENNReal.ofReal_lt_top (r := wt i))
  · simp

theorem arrayMass_eq (hw : ∀ i, 0 ≤ wt i) (P : (RatFunc k → Fin 4) → Prop)
    (hm : MeasurableSet {x : ColorSpace k | P x.val})
    (hp : ∀ x, P x → ∃ t, seen t x) :
    arrayMass wt χ {x | P x.val} = ENNReal.ofReal (mass wt (fun i => P (χ i))) := by
  rw [arrayMass, Measure.finsetSum_apply, mass,
    ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (hw i) (flag_nn _))]
  refine Finset.sum_congr rfl fun i _ => ?_
  split
  next h =>
    rw [Measure.smul_apply,smul_eq_mul,Measure.dirac_apply' _ hm]
    by_cases g : P (χ i)
    · have mem : (⟨χ i,h⟩ : ColorSpace k) ∈ {x : ColorSpace k | P x.val} := g
      rw [indicator_of_mem mem,Pi.one_apply,mul_one,flag_true g,mul_one]
    · have mem : (⟨χ i,h⟩ : ColorSpace k) ∉ {x : ColorSpace k | P x.val} := g
      rw [indicator_of_notMem mem,mul_zero,flag_false g,mul_zero,ENNReal.ofReal_zero]
  next h =>
    have g : ¬P (χ i) := fun q => h (hp _ q)
    rw [flag_false g,mul_zero,ENNReal.ofReal_zero,Measure.coe_zero,Pi.zero_apply]

theorem arrayMass_real (hw : ∀ i, 0 ≤ wt i) (P : (RatFunc k → Fin 4) → Prop)
    (hm : MeasurableSet {x : ColorSpace k | P x.val})
    (hp : ∀ x, P x → ∃ t, seen t x) :
    (arrayMass wt χ).real {x | P x.val} = mass wt (fun i => P (χ i)) := by
  rw [Measure.real_def,arrayMass_eq hw P hm hp,ENNReal.toReal_ofReal]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (flag_nn _)

theorem ArrayLaw.correct (h : ArrayLaw S wt χ) (hw : ∀ i, 0 ≤ wt i) :
    CorrectOn (arrayMass wt χ) S := by
  intro t ht
  rw [← h t ht]
  exact arrayMass_eq hw (seen t) (anchor_measurable t) (fun _ h => ⟨t,h⟩)

theorem arrayMass_at (P : (RatFunc k → Fin 4) → Prop)
    (hp : ∀ᵐ x ∂arrayMass wt χ, P x.val) (i : I) (hi : 0 < wt i)
    (used : ∃ t, seen t (χ i)) : P (χ i) := by
  by_contra bad
  have h := ae_iff.mp hp
  rw [arrayMass,Measure.finsetSum_apply] at h
  have g := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => zero_le)).mp h i
    (Finset.mem_univ _)
  have mem : (⟨χ i,used⟩ : ColorSpace k) ∈ {x : ColorSpace k | ¬P x.val} := bad
  rw [dif_pos used,Measure.smul_apply,smul_eq_mul,Measure.dirac_apply_of_mem mem,mul_one] at g
  exact (ENNReal.ofReal_pos.mpr hi).ne' g

theorem allActive_proper {x : RatFunc k → Fin 4} {f : J → RatFunc k}
    (h : allActive (x ∘ f)) : ∃ t, seen t x := by
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩,⟨l,hl⟩⟩ := h
  simp only [Function.comp_apply] at hi hj hl
  refine ⟨{f i,f j,f l},?_⟩
  rw [seen_image]
  simp only [Finset.coe_insert,Finset.coe_singleton,image_insert_eq,image_singleton,hi,hj,hl]

theorem arrayMass_three [Fintype J] (hw : ∀ i, 0 ≤ wt i) (f : J → RatFunc k) :
    (arrayMass wt χ).real {x | usesThree (x.val ∘ f)} =
      mass wt (fun i => allActive (χ i ∘ f)) := by
  have hm := three_measurable (Finset.univ.image f)
  rw [three_as_image] at hm
  exact arrayMass_real hw (fun x => allActive (x ∘ f)) hm (fun _ p => allActive_proper p)

theorem ArrayLaw.excludes_ops (h : ArrayLaw S wt χ) (hw : ∀ i, 0 ≤ wt i)
    {w : k} {d : ℕ} (hs : opSet w (d+5) ⊆ S) (i : I) (hi : 0 < wt i) :
    ExcludesOn (opSet w d) (χ i) := by
  by_cases used : ∃ t, seen t (χ i)
  · exact arrayMass_at (ExcludesOn _) ((h.correct hw).excludes_ops hs) i hi used
  intro o _ u _ v _ l _ m _ r _ huv _ _ _ _ _ _ _ p he
  have hc := eight_proper huv he
  obtain ⟨t,ht⟩ := allActive_proper (x := p.val ∘ χ i) (f := edgeList o l m u v) hc
  exact used ⟨t,(paint_iff p t _).mp ht⟩

theorem ArrayLaw.triple [Fintype J] (h : ArrayLaw S wt χ) (hw : ∀ i, 0 ≤ wt i)
    (f : J → RatFunc k) (hf : ∀ j, f j ∈ S) (pl : inPlane f) (ct : Fintype.card J ≤ 3) :
    mass wt (fun i => allActive (χ i ∘ f)) ≤ 1 :=
  (arrayMass_three hw f).symm.trans_le (triangle_list (h.correct hw) f hf pl ct)

theorem ArrayLaw.plane [Fintype J] (h : ArrayLaw S wt χ) (hw : ∀ i, 0 ≤ wt i)
    (f : J → RatFunc k) (hf : ∀ j, f j ∈ S) (pl : inPlane f) :
    mass wt (fun i => allActive (χ i ∘ f)) ≤ (Fintype.card J : ℝ)^2 / 2 :=
  (arrayMass_three hw f).symm.trans_le (plane_list (h.correct hw) f hf pl)

theorem ArrayLaw.line [Fintype J] (h : ArrayLaw S wt χ) (hw : ∀ i, 0 ≤ wt i)
    (f : J → RatFunc k) {z o u : RatFunc k}
    (hf : ∀ j, f j ∈ S) (hz : z ∈ S) (hl : ∀ j, runs o u (f j))
    (sec : ∀ j, isSection (f j)) (zs : isSection z) :
    mass wt (fun i => allActive (fun j : Option J =>
      χ i (j.elim z f))) ≤ (Fintype.card J : ℝ) := by
  let g := fun j : Option J => j.elim z f
  let t := Finset.univ.image f
  have eq : Finset.univ.image g = insert z t := by
    ext r
    simp only [Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_insert,t]
    constructor
    · rintro ⟨_ | j,rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨j,rfl⟩
    · rintro (rfl | ⟨j,rfl⟩)
      · exact ⟨none,rfl⟩
      · exact ⟨some j,rfl⟩
  have hp : ∀ r ∈ t, r ∈ S ∧ runs o u r ∧ isSection r := by
    intro r hr
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hr
    exact ⟨hf j, hl j, sec j⟩
  have pl : inPlane (fun i : ↥(insert z t) => i.val) := by
    refine ⟨0,1,one_ne_zero,fun i => ⟨i.val,?_,by simp⟩⟩
    rcases Finset.mem_insert.mp i.property with he|he
    · exact he.symm ▸ zs
    · exact (hp _ he).2.2
  have ht : insert z t ⊆ S := Finset.insert_subset hz (fun r hr => (hp r hr).1)
  have le := line_insert_bound (h.correct hw) ht pl (fun r hr => (hp r hr).2.1)
  have he := arrayMass_three (χ := χ) hw g
  rw [← three_as_image,eq] at he
  refine he.symm.trans_le (le.trans ?_)
  have hn : t.card ≤ Fintype.card J := Finset.card_image_le.trans Finset.card_univ.le
  exact_mod_cast hn

#print axioms ArrayLaw.correct
#print axioms ArrayLaw.excludes_ops
#print axioms ArrayLaw.triple
#print axioms ArrayLaw.plane
#print axioms ArrayLaw.line
end ConcreteF.Final
