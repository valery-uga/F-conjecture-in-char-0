import ResidualExceptions
import VecTreeMatch

/-!
# Coupling a rounded law to its finite target

We use exact cell probabilities, so no maximal coupling or additional
error is needed. A target weight times a conditional cell probability
is the joint mass. Summing the subprobabilities over all cells and
using exact normalization gives the second marginal even when some
indices of either law carry zero weight.
-/
open MeasureTheory Set
open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.TriEnergy.Tree
noncomputable section
namespace ConcreteF.TriEnergy.Residual

variable {I B X k J : Type} [MeasurableSpace X] [Fintype B]

omit [Fintype B] in
theorem mixture_comm (w : Law I) (q : Law B) (μ : I → B → Measure X) :
    mixture w (fun i => mixture q (μ i)) =
    mixture q (fun b => mixture w (fun i => μ i b)) := by
  ext D _
  simp only [mixture,Measure.finsetSum_apply,Measure.smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem mixture_real (w : Law I) (μ : I → Measure X)
    [∀ i, IsProbabilityMeasure (μ i)] (D : Set X) :
    (mixture w μ).real D = w.eval (fun i => (μ i).real D) := by
  have hn (i : w.idx) : (ENNReal.ofReal (w.p i) • μ (w.point i)) D ≠ ⊤ := by
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  rw [Measure.real_def,mixture,Measure.finsetSum_apply,
    ENNReal.toReal_sum (fun i _ => hn i)]
  unfold Law.eval wgt
  exact Finset.sum_congr rfl fun i _ => by
    rw [Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (w.valid.nn i)]
    rfl

variable [Field k] {z : k} {e : ℕ} {t : ℝ} {q : ScalarLaw z e t}

theorem scalar_atom (q : ScalarLaw z e t) (a : ↥q.support) :
    (scalar q).eval (fun x => flag (x = a.val)) = q.p a := by
  change (∑ i : ↥q.support, q.p i * flag (i.val = a.val)) = _
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · rw [flag_true rfl,mul_one]
  exact fun _ _ ne => by rw [flag_false (fun h => ne (Subtype.ext h)),mul_zero]

theorem atom_le_one (q : ScalarLaw z e t) {r : X → k} (hr : Fibers r) (μ : Measure X)
    [IsProbabilityMeasure μ] :
    ∑ i : ↥q.support, μ.real {x | r x = i.val} ≤ 1 := by
  let D (i : ↥q.support) := {x | r x = i.val}
  have dis : Pairwise (Function.onFun Disjoint D) := by
    intro i j ne
    exact disjoint_left.mpr fun _ hx hy => ne (Subtype.ext (Eq.trans (Eq.symm hx) hy))
  rw [← measureReal_iUnion_fintype dis (fun i => hr _)]
  exact measureReal_le_one

theorem Atomic.coupling {p : B → ℝ} (hp : IsLaw p)
    {ν : B → Measure X} [∀ b, IsProbabilityMeasure (ν b)] {r : X → k}
    (h : Atomic (mixture (Law.pack p hp id) ν) r (scalar q))
    (hr : Fibers r) (ht : 0 ≤ t) (good : k → B → Prop)
    (valid : ∀ b, ∀ᵐ x ∂ν b, good (r x) b) :
    Nonempty (Coupling q.p p (fun a b => good a.val b) t) := by
  let joint (u : ↥q.support × B) := p u.2*(ν u.2).real {x | r x = u.1.val}
  have first (a : ↥q.support) : ∑ b, joint (a,b) = q.p a := by
    rw [← scalar_atom q a,h.content hr,mixture_real]
    rfl
  have total : ∑ u, joint u = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [first,q.law.total]
  have bound (b : B) : ∑ a, joint (a,b) ≤ p b := by
    simp only [joint,← Finset.mul_sum]
    exact mul_le_of_le_one_right (hp.nn b) (atom_le_one q hr _)
  have second (b : B) : ∑ a, joint (a,b) = p b := by
    by_contra neq
    have lt := Finset.sum_lt_sum (s := Finset.univ)
      (fun i _ => bound i) ⟨b,Finset.mem_univ _,lt_of_le_of_ne (bound b) neq⟩
    rw [Finset.sum_comm,← Fintype.sum_prod_type,hp.total,total] at lt
    exact lt_irrefl _ lt
  refine ⟨⟨joint,⟨fun _ => mul_nonneg (hp.nn _) measureReal_nonneg,total⟩,?_,?_,?_⟩⟩
  · intro f
    rw [wgt,Fintype.sum_prod_type]
    simp only [← Finset.sum_mul,first,wgt]
  · intro f
    rw [wgt,Fintype.sum_prod_type,Finset.sum_comm]
    simp only [← Finset.sum_mul,second,wgt]
  refine le_trans (le_of_eq ?_) ht
  apply Finset.sum_eq_zero
  rintro ⟨a,b⟩ _
  by_cases g : good a.val b
  · exact mul_eq_zero_of_right _ (flag_false (not_not.mpr g))
  have null : (ν b) {x | r x = a.val} = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp (valid b))
    intro x hx ok
    exact g ((show r x = a.val from hx) ▸ ok)
  simp only [joint,Measure.real_def,null,ENNReal.toReal_zero,mul_zero,zero_mul]

theorem Atomic.matched {p : B → ℝ} (hp : IsLaw p)
    {ν : B → Measure X} [∀ b, IsProbabilityMeasure (ν b)] {r : X → k}
    (h : Atomic (mixture (Law.pack p hp id) ν) r (scalar q))
    (hr : Fibers r) (ht : 0 ≤ t) (good : k → B → Prop)
    (valid : ∀ b, ∀ᵐ x ∂ν b, good (r x) b) (o : Offer kˣ J)
    (clean : B → B → B → Prop) (ratio : B → B → B → kˣ)
    (enter : ∀ a b c x y u, good a x → good b y → good c u → clean x y u →
      c-a ≠ 0 ∧ ∃ s ∈ o.tests, b-a = (c-a) * ((ratio x y u * s : kˣ) : k)) :
    Matched o p clean ratio q :=
  ⟨_,h.coupling hp hr ht good valid,fun a b c => enter a.val b.val c.val⟩

#print axioms Atomic.coupling
#print axioms Atomic.matched
end ConcreteF.TriEnergy.Residual
