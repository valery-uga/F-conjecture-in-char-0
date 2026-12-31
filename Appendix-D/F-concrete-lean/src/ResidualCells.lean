import ResidualSample
import ResidualWrap

/-!
# Principal covariance by equidecomposition of cells

For two lattice-equivariant rounding schemes on the same space, the two
cells of a fixed label are translates piece by piece. Whenever both lie
entirely in one uniform box, their probabilities agree exactly. This
comparison avoids any Jacobian of a local-field multiplication.
-/

open MeasureTheory Set
open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.TriEnergy.Tree
noncomputable section
namespace ConcreteF.TriEnergy.Residual

variable {X k : Type} [MeasurableSpace X] [AddCommGroup X] [AddCommGroup k]

/-- Uniformity is needed only on the specified region. -/
def UniformOn (μ : Measure X) (B : Set X) :=
  ∀ s t : Set X, MeasurableSet s → MeasurableSet t → s ⊆ B → t ⊆ B →
    ∀ a : X, (fun x => x+a) '' s = t → μ s = μ t

/-- A rounding map whose values lie in the label subgroup. -/
structure Cells (Λ : AddSubgroup k) (j : k →+ X) (r : X → k) : Prop where
  fibers : Fibers r
  mem : ∀ x, r x ∈ Λ
  add : ∀ x b, b ∈ Λ → r (x+j b) = r x+b

namespace Cells
variable {Λ : AddSubgroup k} {j : k →+ X} {r s : X → k} {B : Set X}
  {μ : Measure X}

theorem fiber_shift (a : Cells Λ j r) (b : Cells Λ j s) (i l : k)
    (hi : i ∈ Λ) (hl : l ∈ Λ) :
    (fun x => x + j (i-l)) '' {x | r x = i ∧ s x = l} =
      {x | s x = i ∧ r x = (i+i)-l} := by
  ext y
  constructor
  · rintro ⟨x,⟨hx,hx'⟩,rfl⟩
    change s (x + j (i-l)) = i ∧ r (x + j (i-l)) = i+i-l
    rw [a.add _ _ (Λ.sub_mem hi hl),b.add _ _ (Λ.sub_mem hi hl),hx,hx']
    constructor <;> abel
  rintro ⟨hy,hy'⟩
  refine ⟨y + j (l-i),?_,?_⟩
  · change r (y + j (l-i)) = i ∧ s (y + j (l-i)) = l
    rw [a.add _ _ (Λ.sub_mem hl hi),b.add _ _ (Λ.sub_mem hl hi),hy,hy']
    constructor <;> abel
  rw [map_sub,map_sub]
  abel

theorem fiber_inter (a : Cells Λ j r) (b : Cells Λ j s)
    (un : UniformOn μ B) (i : k) (ri : {x | r x = i} ⊆ B)
    (si : {x | s x = i} ⊆ B) (l : k) :
    μ {x | r x = i ∧ s x = l} = μ {x | s x = i ∧ r x = i+i-l} := by
  by_cases hi : i ∈ Λ
  · by_cases hl : l ∈ Λ
    · exact un _ _ ((a.fibers _).inter (b.fibers _)) ((b.fibers _).inter (a.fibers _))
        (fun x h => ri h.1) (fun x h => si h.1) _ (a.fiber_shift b i l hi hl)
    have e : {x | r x = i ∧ s x = l} = ∅ :=
      eq_empty_of_forall_notMem fun x h => hl (h.2 ▸ b.mem x)
    have e' : {x | s x = i ∧ r x = i+i-l} = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x h
      apply hl
      have t := Λ.sub_mem (Λ.add_mem hi hi) (a.mem x)
      rw [h.2,sub_sub_cancel] at t
      exact t
    rw [e,e']
  have e : {x | r x = i ∧ s x = l} = ∅ :=
    eq_empty_of_forall_notMem fun x h => hi (h.1 ▸ a.mem x)
  have e' : {x | s x = i ∧ r x = i+i-l} = ∅ :=
    eq_empty_of_forall_notMem fun x h => hi (h.1 ▸ b.mem x)
  rw [e,e']

theorem partition [Countable k] (a : Cells Λ j r) (b : Cells Λ j s) (i : k)
    (μ : Measure X) :
    μ {x | r x = i} = ∑' l : k, μ {x | r x = i ∧ s x = l} := by
  have eq : {x | r x = i} = ⋃ l : k, {x | r x = i ∧ s x = l} := by
    ext x
    simp
  rw [eq]
  refine measure_iUnion ?_ (fun l => (a.fibers i).inter (b.fibers l))
  intro u v ne
  exact Set.disjoint_left.mpr fun _ hu hv => ne (hu.2.symm.trans hv.2)

theorem fiber_eq [Countable k] (a : Cells Λ j r) (b : Cells Λ j s)
    (un : UniformOn μ B) (i : k) (ri : {x | r x = i} ⊆ B)
    (si : {x | s x = i} ⊆ B) :
    μ {x | r x = i} = μ {x | s x = i} := by
  rw [a.partition b i μ,b.partition a i μ]
  exact (tsum_congr (a.fiber_inter b un i ri si)).trans
    ((Equiv.subLeft (i+i)).tsum_eq (fun l => μ {x | s x = i ∧ r x = l}))

end Cells

section Error
variable {X Y : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {r : X → Y} {q : Law Y}

omit [IsProbabilityMeasure μ] in
theorem Atomic.content (rep : Atomic μ r q) (hr : Fibers r) (i : Y) :
    q.eval (fun x => flag (x = i)) = μ.real {x | r x = i} := by
  rw [rep]
  have e : (fun x => flag (r x = i)) = {x | r x = i}.indicator (fun _ => (1:ℝ)) := by
    funext x
    by_cases hx : r x = i <;> simp [flag, Set.indicator, hx]
  rw [e,integral_indicator (hr _),setIntegral_const,smul_eq_mul,mul_one]

omit [IsProbabilityMeasure μ] in
theorem Atomic.bad [Countable Y] (rep : Atomic μ r q) (hr : Fibers r)
    (good : Y → Prop) :
    q.eval (fun y => flag (¬good y)) = μ.real {x | ¬good (r x)} := by
  have hm : MeasurableSet {x | ¬good (r x)} := by
    have eq : {x | ¬good (r x)} = ⋃ i : Y, {x | r x = i ∧ ¬good i} := by ext; simp
    rw [eq]
    refine MeasurableSet.iUnion fun i => ?_
    by_cases p : good i
    · simp [p]
    simpa [p] using hr i
  rw [rep]
  have e : (fun x => flag (¬good (r x))) =
      {x | ¬good (r x)}.indicator (fun _ => (1:ℝ)) := by
    funext x
    by_cases hx : good (r x) <;> simp [flag, Set.indicator, hx]
  rw [e,integral_indicator hm,setIntegral_const,smul_eq_mul,mul_one]

theorem Law.cut (a : Law Y) (S : Finset Y) (h : ∀ i, a.point i ∈ S)
    (F : Y → ℝ) :
    a.eval F = ∑ y ∈ S, a.eval (fun x => flag (x = y)) * F y := by
  simp only [Law.eval,wgt,Function.comp_apply,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Finset.sum_eq_single_of_mem _ (h i)]
    · rw [flag_true rfl,one_mul]
    exact fun _ _ ne => by rw [flag_false (Ne.symm ne),zero_mul,mul_zero]

theorem law_comparison {a b : Law Y} (good : Y → Prop)
    (agree : ∀ y, good y → a.eval (fun x => flag (x = y)) =
      b.eval (fun x => flag (x = y)))
    {t : ℝ} (ha : a.eval (fun y => flag (¬good y)) ≤ t)
    (hb : b.eval (fun y => flag (¬good y)) ≤ t) : Close (2*t) a b := by
  intro F hf
  let G (y : Y) := if good y then F y else 0
  let S := Finset.univ.image a.point ∪ Finset.univ.image b.point
  have eq : a.eval G = b.eval G := by
    rw [a.cut S (fun i => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))),
      b.cut S (fun i => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h : good y
    · rw [agree y h]
    simp [G,h]
  have part (p : Law Y) : |p.eval F - p.eval G| ≤ p.eval (fun y => flag (¬good y)) := by
    rw [← Law.sub]
    refine (p.abs_le _).trans (p.mono fun y => ?_)
    by_cases h : good y
    · simp [G,h]
    simpa [G,h] using hf y
  calc
    _ ≤ |a.eval F - a.eval G| + |a.eval G - b.eval F| := abs_sub_le _ _ _
    _ ≤ t+t := by
      refine add_le_add ((part a).trans ha) ?_
      rw [abs_sub_comm,eq]
      exact (part b).trans hb
    _ = _ := (two_mul _).symm
end Error

section Compare
variable [Countable k] {Λ : AddSubgroup k} {j : k →+ X} {r s : X → k} {B : Set X}
    {μ : Measure X} [IsProbabilityMeasure μ]
    {p q : Law k} {t : ℝ}

/-- Cells of both partitions lie inside the same box whenever
the common lattice label is in the interior. -/
theorem Cells.compare (a : Cells Λ j r) (b : Cells Λ j s)
    (un : UniformOn μ B) (rp : Atomic μ r p) (sq : Atomic μ s q)
    (A : Set X) (loss : μ.real Aᶜ ≤ t)
    (inside : ∀ x ∈ A, ∀ y, r y = r x ∨ s y = r x ∨ r y = s x ∨ s y = s x → y ∈ B) :
    Close (2*t) p q := by
  let good := fun i => {x | r x = i} ⊆ B ∧ {x | s x = i} ⊆ B
  apply law_comparison good
  · rintro i ⟨ri,si⟩
    rw [rp.content a.fibers,sq.content b.fibers,Measure.real_def,Measure.real_def,
      a.fiber_eq b un i ri si]
  · rw [rp.bad a.fibers]
    apply le_trans _ loss
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro x bad hx
    exact bad ⟨fun y h => inside x hx y (.inl h),fun y h => inside x hx y (.inr (.inl h))⟩
  · rw [sq.bad b.fibers]
    apply le_trans _ loss
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro x bad hx
    exact bad ⟨fun y h => inside x hx y (.inr (.inr (.inl h))),
      fun y h => inside x hx y (.inr (.inr (.inr h)))⟩
end Compare

#print axioms Cells.compare
#print axioms Cells.fiber_eq
#print axioms law_comparison
end ConcreteF.TriEnergy.Residual
