import ResidualShift

/-!
# The arithmetic estimate from local probability data

This module assembles a finite arithmetic experiment from tests on
ordinary local laws. Only the input probabilities and a geometric
partition are specified. All finite probability arrays, the joint
samples and the selected output law are obtained in the proof.

The underlying set of full measure may vary by round. In particular,
it may record which of the disjoint sets of reserved places contains
the nonintegral coordinates of a sample.
-/
open MeasureTheory Set
open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.TriEnergy.Tree
noncomputable section
namespace ConcreteF.TriEnergy.Residual

open Cyclic Scale
variable {X H k J K L I : Type} [MeasurableSpace X] [AddCommGroup X] [MeasurableSub X]
    [CommMonoid H] [Field k] [Countable k] [Fintype J] [DecidableEq J]
    [Fintype K] [Nonempty K] {t : ℝ} {e : ℕ} {z : k}

/-- One round of probability data, before selecting any test vectors.
The law attached to a list is allowed to be a mixture of boxes. -/
structure Allocation (R : Scale H X k) (M : J → H) (N : ℕ) (μ ν : Measure X)
    (S : K → Finset kˣ) (pairs : Finset (k × k)) (P : ScalarLaw z e t → Prop) where
  part : K → Measure X
  prob : ∀ i, IsProbabilityMeasure (part i)
  domain : Set X
  full : ∀ᵐ x ∂mixture (Law.uniform K) part, x ∈ domain
  j : H → k →+ X
  Λ : Subring k
  coords : ∀ h, Cells Λ.toAddSubgroup (j h) (R.round h)
  integral : ∀ b ∈ pairs, b.1 ∈ Λ ∧ b.2 ∈ Λ
  center : k × k → X → X → X
  first : Split (2*t) (R.mul ∘ M) μ ν
  short : ∀ g : Grid J N, ∀ x ∈ domain, RatFunc.C (R.round (point M g) x) ∈ opSet z e
  atom : ∀ g : Grid J N, ∀ y, (mixture (Law.uniform K) part).real
    {x | R.round (point M g) x = y} ≤ t
  allowed : ∀ (g : Grid J N) (q : ScalarLaw z e t),
    Atomic (mixture (Law.uniform K) part) (R.round (point M g)) (scalar q) → P q
  finite : ∀ i p h, FiniteSamples (shiftBy (part i) p) (R.round h)
  move : ∀ b ∈ pairs, ∀ x ∈ domain, ∀ y ∈ domain, ∀ i, ∀ g : Grid J N,
    TV (4*t) (part i) (shiftBy (part i)
      (j (point M g) (b.1*R.round (point M g) x + b.2*R.round (point M g) y) - center b x y))
  split : ∀ b ∈ pairs, ∀ x ∈ domain, ∀ y ∈ domain, ∀ i,
    Split (2*t) (R.mul ∘ M) (shiftBy (part i) (center b x y)) ν
  good : ∀ b ∈ pairs, ∀ x ∈ domain, ∀ y ∈ domain, ∃ exc : Finset K, exc.card ≤ 2 ∧
    ∀ i, i ∉ exc → ∀ a : ↥(S i), ∃ (s : J) (p : X → X), Measurable p ∧
      TV t (μ.map (R.mul (M s))) (μ.map p) ∧
      (∀ g : Grid J N, Principal t μ (R.round (point M g)) a.val.val p) ∧
      TV (2*t) (shiftBy (part i) (center b x y))
        ((shiftBy (part i) (center b x y)).map (R.mul (M s)))

variable {R : Scale H X k} {M : J → H} {N : ℕ} {μ ν : Measure X}
    {U V : Profile H k} {S : K → Finset kˣ} {pairs : Finset (k × k)}
    {P : ScalarLaw z e t → Prop}

theorem Allocation.trial (A : Allocation R M N μ ν S pairs P)
    (u : R.Realizes μ U) (v : R.Realizes ν V) :
    Nonempty (Trial (A := ↥A.domain) M N U V S pairs P) := by
  let _ : ∀ i, IsProbabilityMeasure (A.part i) := A.prob
  obtain ⟨outer,q,coupled,exactq⟩ := rounded_joint A.full
    (fun g => R.fibers (point M g)) A.short A.atom
  choose W rep using fun i p => R.exists_profile (A.finite i p)
  let r (x : ↥A.domain) (g : Grid J N) := R.round (point M g) x.val
  refine ⟨⟨u.refine v A.first,outer,r,q,fun g => A.allowed g _ (exactq g),coupled,
    fun b x y i => W i (A.center b x.val y.val),?_,?_,?_⟩⟩
  · intro b hb x y g
    exact (A.coords (point M g)).pair_rounded (x := x.val) (y := y.val)
      (Law.uniform K) (A.integral b hb) (exactq g)
      (fun i => rep i _ (point M g)) (fun i => A.move b hb _ x.property _ y.property i g)
      _ _ rfl rfl
  · intro b hb x y i
    exact (rep i _).refine v (A.split b hb _ x.property _ y.property i)
  intro b hb x y
  obtain ⟨exc,cnt,work⟩ := A.good b hb _ x.property _ y.property
  exact ⟨exc,cnt,fun i hi => u.stable_both (rep i _) (work i hi)⟩

/-- Reference laws may be fixed independently of the laws in all
earlier and later rounds. This is the required order of quantifiers
for the telescoping comparison. -/
structure MeasuredPlan (R : Scale H X k) (M : J → H) (N : ℕ)
    (K : Type) [Fintype K] [Nonempty K] (o : Offer kˣ L)
    (pairs : Finset (k × k)) (P : ScalarLaw z e t → Prop) where
  wide : 1 ≤ ((N:ℝ)+2)*t
  rounds : ℕ
  enough : 1 < (rounds:ℝ)*t
  count : 2 ≤ (Fintype.card K:ℝ)*t
  rho : ℕ → Measure X
  prob : ∀ i, IsProbabilityMeasure (rho i)
  finite : ∀ i h, FiniteSamples (rho i) (R.round h)
  call : ℕ → K → L
  data : ∀ i, i < rounds → Allocation R M N (rho i) (rho (i+1))
    (fun j => o.lists (call i j)) pairs P

variable {o : Offer kˣ L} [Fintype I]

theorem MeasuredPlan.experiment (a : MeasuredPlan R M N K o pairs P)
    (T : Table k) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (m c l u : I → k)
    (hp : ∀ i, (l i,u i) ∈ pairs) {d : ℝ} (hd : (pairs.card:ℝ) ≤ d)
    (ht : 0 < t) :
    Experiment T w m c l u o d P := by
  let _ : ∀ i, IsProbabilityMeasure (a.rho i) := a.prob
  choose U rep using fun i => R.exists_profile (a.finite i)
  intro f hf size σ hσ _ small
  let Q := fun i => cost T w m c f (cells M N (U i))
  obtain ⟨j,hj,gap⟩ := telescope Q a.enough (cost_nn T m c w hw _)
    ((cost_le T m c hf w hw _).trans size)
  obtain ⟨trial⟩ := (a.data j hj).trial (rep j) (rep (j+1))
  let r := trial.toRound a.wide
  have test (i : K) : Small T w m c f σ (o.lists (a.call j i)) := small _
  obtain ⟨g,hit⟩ := select_law T m c l u w hw f r.coupled pairs hp hd ht hσ
    (r.cost_shifted hw hf size ht hσ a.count gap test)
  exact ⟨⟨r.q g,r.allowed g⟩,hit⟩

#print axioms Allocation.trial
#print axioms MeasuredPlan.experiment
end ConcreteF.TriEnergy.Residual
