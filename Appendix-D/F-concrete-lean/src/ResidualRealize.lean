import ResidualCells
import ResidualProductBox
import ResidualProductMix

/-!
# Discretizing the refinement and the two stability estimates

All comparisons here occur at a single ordinary exponent. A reference
measure is represented by its actual cell masses. Thus refinement and
stability under a change of probability pass to the labels without loss.
Only the change of partition in the principal action incurs an error.
-/
open MeasureTheory Set
open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.TriEnergy.Tree
noncomputable section
namespace ConcreteF.TriEnergy.Residual

variable {X Y H J I k K : Type} [MeasurableSpace X]

theorem Fibers.test [Countable Y] {r : X → Y} (hr : Fibers r) (f : Y → ℝ) :
    Measurable (fun x => f (r x)) := by
  intro B _
  have eq : (fun x => f (r x)) ⁻¹' B = ⋃ y : Y, {x | r x = y ∧ f y ∈ B} := by
    ext x
    simp
  rw [eq]
  refine MeasurableSet.iUnion fun i => ?_
  by_cases p : f i ∈ B
  · simpa only [p,and_true] using hr i
  simp [p]

def FiniteSamples (μ : Measure X) (r : X → Y) :=
  ∃ D : Set X, (∀ᵐ x ∂μ, x ∈ D) ∧ (r '' D).Finite

theorem FiniteSamples.realize {μ : Measure X} [IsProbabilityMeasure μ]
    {r : X → Y} (fin : FiniteSamples μ r) (hr : Fibers r) :
    ∃ p, Atomic μ r p := by
  obtain ⟨_,full,small⟩ := fin
  obtain ⟨p,hp,_⟩ := finite_image_law full hr small
  exact ⟨p,hp⟩

/-- Common finite list of multipliers. The weights may depend on the
source measure, but remain independent of the exponent. -/
def Split (ε : ℝ) (D : J → X → X) (μ ν : Measure X) :=
  ∃ a : Law J, ∀ f : X → ℝ, Measurable f → (∀ x, |f x| ≤ 1) →
    |(∫ x, f x ∂μ) - a.eval (fun i => ∫ y, f (D i y) ∂ν)| ≤ ε

theorem LocalRefinement.split [Fintype I] {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {F : X × X → X} {s : X → I}
    {r : I → X} {a b c ε : ℝ} (h : LocalRefinement μ ν F s r a b c)
    (le : b+c+2*a ≤ ε) {D : J → X → X}
    (include' : ∀ i, ∃ j, ∀ x, D j x = F (r i,x)) : Split ε D μ ν := by
  choose j eq using include'
  obtain ⟨q,_,close⟩ := h.refine
  refine ⟨q.map j,?_⟩
  intro f hf fb
  simp only [Law.map_eval,eq]
  exact (close f hf fb).trans le

theorem Split.mixture (p : Law I) {ε : ℝ} {D : J → X → X}
    {μ : I → Measure X} [∀ i, IsProbabilityMeasure (μ i)] {ν : Measure X}
    (h : ∀ i, Split ε D (μ i) ν) : Split ε D (Residual.mixture p μ) ν := by
  choose a ha using h
  refine ⟨p.bind a,?_⟩
  intro f hf hb
  rw [integral_mixture _ _ hf hb,Law.bind_eval,← Law.sub]
  exact p.abs_le_of fun i => ha i f hf hb

variable [CommMonoid H]

/-- The geometric rounding map is a single partition evaluated at
the product of the ordinary dilation and the sampled point. -/
structure Scale (H X k : Type) [CommMonoid H] [MeasurableSpace X] where
  mul : H → X → X
  round : H → X → k
  measurable : ∀ a, Measurable (mul a)
  fibers : ∀ h, Fibers (round h)
  prod : ∀ a h x, round (a*h) x = round h (mul a x)

namespace Scale

variable {R : Scale H X k} {M : J → H} {N : ℕ} {t : ℝ}
    {μ ν : Measure X} {U V : Profile H k}

def Realizes (R : Scale H X k) (μ : Measure X) (U : Profile H k) :=
  ∀ h, Atomic μ (R.round h) (U h)

theorem exists_profile (R : Scale H X k) [IsProbabilityMeasure μ]
    (fin : ∀ h, FiniteSamples μ (R.round h)) :
    ∃ U, R.Realizes μ U := by
  choose U rep using fun h => (fin h).realize (R.fibers h)
  exact ⟨U,rep⟩

open Cyclic
variable [Countable k]

theorem Realizes.refine [Fintype J] (u : R.Realizes μ U) (v : R.Realizes ν V)
    (h : Split (2*t) (R.mul ∘ M) μ ν) : Refinement M N t U V := by
  obtain ⟨a,est⟩ := h
  refine ⟨a,?_⟩
  intro g f hf
  rw [u _ _,Law.bind_eval]
  simp_rw [fun i => v (M i * point M g) f,R.prod]
  exact est _ ((R.fibers _).test f) (fun x => hf _)

theorem Realizes.stable (u : R.Realizes μ U) (a h : H)
    (close : TV t μ (μ.map (R.mul a))) :
    Close t (U h) (U (a*h)) := by
  intro f hf
  have m := (R.fibers h).test f
  have err := close _ m fun x => hf _
  rw [integral_map (R.measurable a).aemeasurable m.aestronglyMeasurable] at err
  rw [u _ _,u _ _]
  simp_rw [R.prod]
  exact err

variable [Field k]

/-- Defect for changing the cell partition by a principal scalar. -/
def Principal (t : ℝ) (μ : Measure X) (r : X → k) (a : k) (p : X → X) :=
  ∀ f : k → ℝ, (∀ x, |f x| ≤ 1) →
    |(∫ x, f (r (p x)) ∂μ) - (∫ x, f (a*r x) ∂μ)| ≤ t

theorem Realizes.principal (u : R.Realizes μ U) (a h : H) (p : X → X) (b : k)
    (pm : Measurable p) (close : TV t (μ.map (R.mul a)) (μ.map p))
    (pr : Principal t μ (R.round h) b p) :
    Close (2*t) (U (a*h)) ((U h).map (fun x => b*x)) := by
  intro f hf
  have m := (R.fibers h).test f
  have err := close _ m fun x => hf _
  rw [integral_map (R.measurable a).aemeasurable m.aestronglyMeasurable,
    integral_map pm.aemeasurable m.aestronglyMeasurable] at err
  rw [Law.map_eval,u _ _,u _ _,two_mul]
  simp_rw [R.prod]
  exact (abs_sub_le _ _ _).trans (add_le_add err (pr f hf))

theorem principal_of_cells [AddCommGroup X] [IsProbabilityMeasure μ]
    {Λ : AddSubgroup k} {j : k →+ X} {r : X → k} {a : k}
    {p : X → X} {B : Set X} {q : Law k}
    (ha : a ≠ 0) (first : Cells Λ j r)
    (second : Cells Λ j (fun x => a⁻¹ * r (p x))) (un : UniformOn μ B)
    (rep : Atomic μ r q) (fin : FiniteSamples μ (fun x => a⁻¹ * r (p x)))
    (A : Set X) (loss : μ.real Aᶜ ≤ t/2)
    (inside : ∀ x ∈ A, ∀ y, r y = r x ∨ a⁻¹*r (p y) = r x ∨
      r y = a⁻¹*r (p x) ∨ a⁻¹*r (p y) = a⁻¹*r (p x) → y ∈ B) :
    Principal t μ r a p := by
  obtain ⟨q',rep'⟩ := fin.realize second.fibers
  have close := first.compare second un rep rep' A loss inside
  intro f hf
  have est := close_symm close (fun x => f (a*x)) (fun x => hf _)
  rw [rep' _,rep _,show 2*(t/2) = t by ring] at est
  simpa only [mul_inv_cancel_left₀ ha] using est

theorem Realizes.stable_both [Fintype J] {S : Finset kˣ}
    (u : R.Realizes μ U) (v : R.Realizes ν V)
    (witness : ∀ x : ↥S, ∃ (i : J) (p : X → X), Measurable p ∧
      TV t (μ.map (R.mul (M i))) (μ.map p) ∧
      (∀ g : Grid J N, Principal t μ (R.round (point M g)) x.val.val p) ∧
      TV (2*t) ν (ν.map (R.mul (M i)))) :
    Stable M N t S U V := by
  intro x
  obtain ⟨i,p,m,c,h,s⟩ := witness x
  exact ⟨i,fun g => ⟨u.principal _ _ _ _ m c (h g),v.stable _ _ s⟩⟩

#print axioms Realizes.stable_both
#print axioms principal_of_cells
#print axioms Realizes.refine
#print axioms LocalRefinement.split
end Scale
end ConcreteF.TriEnergy.Residual
