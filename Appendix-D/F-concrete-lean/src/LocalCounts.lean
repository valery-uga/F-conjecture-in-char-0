import LocalMarginal

/-!
# Tricolor counts inside a finite test

The label map can be any finite frame inside the list. The sharp quadratic
bound follows from the exact all-cost identity. Only the finite local
hypothesis CorrectOn is used.
-/
open Set TopologicalSpace Filter MeasureTheory
open scoped Classical ENNReal
open RationalSections.Rooted RationalSections.LabelHeight RationalSections.Compactness
noncomputable section
namespace ConcreteF

variable {k : Type*} [Field k] {S : Finset (RatFunc k)} {μ : Mass k} [IsFiniteMeasure μ]
variable {I : Type*} [Fintype I] {l : I → RatFunc k}

theorem plane_obs [DecidableEq I] (h : CorrectOn μ S) (hl : ∀ i, l i ∈ S) (inj : Function.Injective l) (p : inPlane l)
    (t : Finset I) (ht : 3 ≤ t.card) :
    ∑ c : Swatch I, weight μ l c * observed (block c) t =
      1 - ∑ L ∈ rays l, face t L := by
  rw [heights _ h hl]
  obtain ⟨i,hi,j,hj,ne⟩ := Finset.one_lt_card.mp (show 1 < t.card by omega)
  obtain ⟨L,⟨hl,il,jl⟩,u⟩ := ruled l inj i j ne.symm
  rw [Finset.sum_eq_single_of_mem L hl (by
    intro y hy ny
    exact if_neg fun ht' => ny (u y ⟨hy,ht' hi,ht' hj⟩))]
  have e : height (t.image l) = 0 ↔ t ⊆ L := by
    rw [flat inj (by omega)]
    constructor
    · rintro ⟨s,hs,sub⟩
      exact u s ⟨hs,sub hi,sub hj⟩ ▸ sub
    exact fun sub => ⟨L,hl,sub⟩
  unfold H face
  by_cases hl' : t ⊆ L
  · simp [hl',e.mpr hl']
  have h0 := mt e.mp hl'
  have hb := p.le t
  simp [hl',show height (t.image l) = 1 by omega]

theorem mass_of_list [DecidableEq I] (l : I → RatFunc k) :
    μ {x | usesThree (x.val ∘ l)} ≠ ∞ ∧
    μ.real {x | usesThree (x.val ∘ l)} = ∑ c : Swatch I, weight μ l c := by
  have e : {x | usesThree (x.val ∘ l)} = outcome l (fun _ => True) := by
    ext x
    constructor
    · intro hx
      exact ⟨⟨_,hx⟩,rfl,trivial⟩
    rintro ⟨c,hc,_⟩
    change x.val ∘ l = c.val at hc
    change usesThree (x.val ∘ l)
    rw [hc]
    exact c.property
  rw [e]
  simpa using outcome_mass (μ := μ) l (fun _ => True)

/-- Formula (3.2), with all two-point lines included at cost zero. -/
theorem plane_exact (h : CorrectOn μ S) (hl : ∀ i, l i ∈ S)
    (inj : Function.Injective l) (p : inPlane l) :
    μ.real {x | usesThree (x.val ∘ l)} =
      allCost (Finset.univ : Finset I) - ∑ L ∈ rays l, allCost L := by
  rw [(mass_of_list (μ := μ) l).2, plane_mass (rays l) (weight μ l)
    block (plane_obs h hl inj p)]

/-- The square-over-two estimate used in the finite sampling argument. -/
theorem plane_bound_real (h : CorrectOn μ S) (hl : ∀ i, l i ∈ S)
    (inj : Function.Injective l) (p : inPlane l) :
    μ.real {x | usesThree (x.val ∘ l)} ≤ (Fintype.card I : ℝ)^2 / 2 := by
  rw [plane_exact h hl inj p]
  have nn (L : Finset I) (_ : L ∈ rays l) : 0 ≤ allCost L := by
    rcases lt_or_ge L.card 3 with hl|hl
    · rw [smallAllCost _ hl]
    have le : 3 ≤ (L.card:ℝ) := by exact_mod_cast hl
    rw [allCost,if_neg (by omega : L.card ≠ 0)]
    nlinarith
  apply le_trans (sub_le_self _ (Finset.sum_nonneg nn))
  rw [allCost,Finset.card_univ]
  split
  · positivity
  have h1 : (1:ℝ) ≤ Fintype.card I := by exact_mod_cast (show 1 ≤ Fintype.card I by omega)
  nlinarith

theorem plane_bound (h : CorrectOn μ S) (hl : ∀ i, l i ∈ S)
    (inj : Function.Injective l) (p : inPlane l) :
    μ {x | usesThree (x.val ∘ l)} ≤ ENNReal.ofReal ((Fintype.card I : ℝ)^2 / 2) := by
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ _), ← Measure.real_def]
  exact ENNReal.ofReal_le_ofReal (plane_bound_real h hl inj p)

theorem outsider (h : CorrectOn μ S) (hl : ∀ i, l i ∈ S)
    (inj : Function.Injective l) (p : inPlane l)
    (o u : RatFunc k) (n : Fintype.card I = (cut l o u).card + 1) (hn : (cut l o u).Nonempty) :
    μ.real {x | usesThree (x.val ∘ l)} = ((cut l o u).card:ℝ)-1 := by
  rw [(mass_of_list (μ := μ) l).2]
  apply one_outsider _ _ _ n hn
  intro t ht
  rw [heights _ h hl]
  have hc := Finset.card_union_add_card_inter t (cut l o u)
  have hc' : (t ∪ cut l o u).card ≤ Fintype.card I := Finset.card_le_univ _
  obtain ⟨i,hi,j,hj,ne⟩ := Finset.one_lt_card.mp
    (show 1 < (t ∩ cut l o u).card by omega)
  obtain ⟨h1,h2⟩ := Finset.mem_inter.mp hi
  obtain ⟨h3,h4⟩ := Finset.mem_inter.mp hj
  have e : height (t.image l) = 0 ↔ t ⊆ cut l o u := by
    constructor
    · rw [flat inj (by omega)]
      rintro ⟨L,hl,hs⟩
      rw [major _ inj (hs h1) (hs h3) ne hl] at hs
      intro a ha
      exact (in_cut _).mpr ((same_run ((in_cut _).mp h2) ((in_cut _).mp h4)
        (inj.ne ne) _).mpr ((in_cut _).mp (hs ha)))
    intro hs
    apply vanishing (o := o) (u := u)
    intro x hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    exact (in_cut _).mp (hs ha)
  unfold H face
  by_cases inL : t ⊆ cut l o u
  · simp [inL,e.mpr inL]
  have h0 := mt e.mp inL
  have hb := p.le t
  simp [inL,show height (t.image l) = 1 by omega]

theorem singleton (h : CorrectOn μ S) (hl : ∀ i, l i ∈ S)
    (inj : Function.Injective l) (p : inPlane l) (i : I)
    (hn : 2 ≤ Fintype.card I) :
    μ (outcome l (single i)) = ENNReal.ofReal (((throughPoint i (rays l)).card:ℝ)-1) := by
  obtain ⟨hf,he⟩ := outcome_mass (μ := μ) l (single i)
  rw [← ENNReal.ofReal_toReal hf,← Measure.real_def,he]
  apply congrArg ENNReal.ofReal
  rw [← singleton_mass i (rays l) (weight μ l) block (plane_obs h hl inj p)
    (two_marks l) (ruled _ inj i) hn]
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold single singletonTest
  rw [mul_ite,mul_one,mul_zero]
  split_ifs <;> rfl

theorem hit_bound (h : CorrectOn μ S)
    (o : RatFunc k) (D : Finset (RatFunc k)) (s : Finset (RatFunc k))
    (hs : insert o s ⊆ S)
    (pl : inPlane (fun x : ↥(insert o s) => x.val)) (sub : (s : Set _) ⊆ onRays o D) :
    μ (hit o s) ≤ budget D := by
  let t := insert o s
  let i : ↥t := ⟨o,Finset.mem_insert_self ..⟩
  let l : ↥t → RatFunc k := Subtype.val
  by_cases ne : (hit o s).Nonempty
  case neg => rw [not_nonempty_iff_eq_empty.mp ne,measure_empty]; exact bot_le
  obtain ⟨x,h0,⟨a,ha,ea⟩,_⟩ := ne
  have hn : 2 ≤ Fintype.card ↥t := by
    rw [Fintype.card_coe]
    refine Finset.one_lt_card.mpr ⟨o,i.property,a,Finset.mem_insert_of_mem ha,?_⟩
    intro e
    rw [e,ea] at h0
    contradiction
  have hw : ∀ j : ↥t, j ≠ i → l j ∈ onRays (l i) D := by
    intro j nj
    exact sub ((Finset.mem_insert.mp j.property).resolve_left (fun e => nj (Subtype.ext e)))
  have he := ray_limit D (l := l) Subtype.val_injective i hw
  apply le_trans (measure_mono (show hit o s ⊆ outcome l (single i) from fun _ => detected))
  rw [ConcreteF.singleton h (fun j : ↥t => hs j.property) Subtype.val_injective pl i hn]
  exact ENNReal.ofReal_le_ofReal (sub_le_sub (Nat.cast_le.mpr he) le_rfl)

#print axioms plane_exact
#print axioms plane_bound_real
#print axioms outsider
#print axioms hit_bound
end ConcreteF
