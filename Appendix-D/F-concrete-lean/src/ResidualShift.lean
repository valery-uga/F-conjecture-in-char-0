import ResidualRealize

/-!
# The common displacement estimate for two samples

A translation by a lattice vector changes each label by that vector
exactly. The remaining translation is the linear combination of the
two rounding errors. Its variation bound passes directly to every
bounded test of the labels. The proof works for all finite mixtures
and uses the same two outer sample points at all exponents.
-/
open MeasureTheory Set
open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.TriEnergy.Tree
noncomputable section
namespace ConcreteF.TriEnergy.Residual

variable {X Y k I : Type} [MeasurableSpace X] [MeasurableSpace Y]

theorem map_mixture (q : Law I) (μ : I → Measure X) {F : X → Y} (m : Measurable F) :
    (mixture q μ).map F = mixture q (fun i => (μ i).map F) := by
  ext B hB
  simp only [Measure.map_apply m hB,mixture,Measure.finsetSum_apply,Measure.smul_apply]

variable [AddCommGroup X] [MeasurableSub X] {μ : Measure X}

def shiftBy (μ : Measure X) (a : X) := μ.map (fun x => x-a)

instance shiftBy_probability (μ : Measure X) [IsProbabilityMeasure μ] (a : X) :
    IsProbabilityMeasure (shiftBy μ a) :=
  Measure.isProbabilityMeasure_map (show Measurable (fun x => x-a) by fun_prop).aemeasurable

theorem shiftBy_shiftBy (μ : Measure X) (a b : X) :
    shiftBy (shiftBy μ a) b = shiftBy μ (a+b) := by
  unfold shiftBy
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def,sub_add_eq_sub_sub]

theorem shiftBy_mixture (q : Law I) (μ : I → Measure X) (a : X) :
    shiftBy (mixture q μ) a = mixture q (fun i => shiftBy (μ i) a) :=
  map_mixture _ _ (by fun_prop)

theorem TV.shift {ε : ℝ} {a b : X} (h : TV ε μ (shiftBy μ (a-b))) :
    TV ε (shiftBy μ a) (shiftBy μ b) := by
  have close := h.symm.map (show Measurable (fun x => x-b) by fun_prop)
  change TV ε (shiftBy (shiftBy μ (a-b)) b) (shiftBy μ b) at close
  rwa [shiftBy_shiftBy,sub_add_cancel] at close

theorem TV.shift_mixture (q : Law I) {ν : I → Measure X}
    [∀ i, IsProbabilityMeasure (ν i)] {ε : ℝ} {a b : X}
    (h : ∀ i, TV ε (ν i) (shiftBy (ν i) (a-b))) :
    TV ε (shiftBy (Residual.mixture q ν) a) (shiftBy (Residual.mixture q ν) b) := by
  rw [shiftBy_mixture,shiftBy_mixture]
  exact TV.mixture_const _ fun i => (h i).shift

variable [Field k] [Countable k] {r : X → k} {Λ : AddSubgroup k} {j : k →+ X}
    {ε : ℝ} {a : k} {p : X} {q : Law k}

omit [MeasurableSub X] [Countable k] in
theorem Cells.sub (h : Cells Λ j r) (x : X) (a : k) (ha : a ∈ Λ) :
    r (x-j a) = r x-a := by
  rw [sub_eq_add_neg,← map_neg,h.add _ _ (Λ.neg_mem ha),sub_eq_add_neg]

theorem Cells.shift_test (h : Cells Λ j r) (ha : a ∈ Λ) (rep : Atomic μ r q)
    (f : k → ℝ) :
    q.eval (fun x => f (x-a)) = ∫ x, f (r x) ∂shiftBy μ (j a) := by
  rw [rep _,shiftBy,integral_map (show Measurable (fun x => x-j a) by fun_prop).aemeasurable
    (h.fibers.test f).aestronglyMeasurable]
  simp_rw [h.sub _ _ ha]

theorem Cells.shift_rounded (h : Cells Λ j r) (ha : a ∈ Λ) (weights : Law I)
    {ν : I → Measure X} [∀ i, IsProbabilityMeasure (ν i)]
    (rep : Atomic (mixture weights ν) r q)
    {V : I → Law k} (v : ∀ i, Atomic (shiftBy (ν i) p) r (V i))
    (move : ∀ i, TV ε (ν i) (shiftBy (ν i) (j a-p))) :
    Close ε (q.map (fun x => x-a)) (weights.bind V) := by
  intro f hf
  have mf := h.fibers.test f
  have bf : ∀ x, |f (r x)| ≤ 1 := fun _ => hf _
  have cm := TV.shift_mixture weights move _ mf bf
  rw [shiftBy_mixture weights ν p,integral_mixture _ _ mf bf] at cm
  rw [Law.map_eval,h.shift_test ha rep f,Law.bind_eval]
  simp_rw [fun i => v i f]
  exact cm

variable {G : Type} {z : k} {e : ℕ} {t : ℝ}

theorem Cells.pair_rounded {Λ : Subring k} (h : Cells Λ.toAddSubgroup j r)
    (weights : Law I) {ν : I → Measure X} [∀ i, IsProbabilityMeasure (ν i)]
    {q : G → ScalarLaw z e t} {b : k × k} {x y : X} {g : G}
    (hb : b.1 ∈ Λ ∧ b.2 ∈ Λ)
    (rep : Atomic (mixture weights ν) r (scalar (q g)))
    {V : I → Law k} (v : ∀ i, Atomic (shiftBy (ν i) p) r (V i))
    (move : ∀ i, TV ε (ν i)
      (shiftBy (ν i) (j (b.1*r x + b.2*r y) - p)))
    (rx ry : G → k) (hx : rx g = r x) (hy : ry g = r y) :
    Close ε (shifted q b rx ry g) (weights.bind V) := by
  have ha : b.1*r x + b.2*r y ∈ Λ :=
    Λ.add_mem (Λ.mul_mem hb.1 (h.mem x)) (Λ.mul_mem hb.2 (h.mem y))
  simp only [shifted,hx,hy,← sub_add_eq_sub_sub]
  exact h.shift_rounded ha weights rep v move

#print axioms Cells.pair_rounded
#print axioms TV.shift_mixture
end ConcreteF.TriEnergy.Residual
