import ResidualInflate
import ResidualProductAffine

/-!
# Stability under masking finite sets of places

The set of integral translations supported on a reserved set acts
trivially on a box whose radii there are at least one. Expanding those
coordinates preserves that property. Therefore an arbitrary shift
integral on the reserved set has the same cost as no shift.
-/
open MeasureTheory Set Metric
open scoped Classical BigOperators
noncomputable section
namespace ConcreteF.TriEnergy.Residual

theorem ae_mixture {I X : Type} [MeasurableSpace X] (w : Law I) {μ : I → Measure X}
    {p : X → Prop} (h : ∀ i, ∀ᵐ x ∂μ i, p x) : ∀ᵐ x ∂mixture w μ, p x := by
  rw [ae_iff,mixture,Measure.finsetSum_apply]
  exact Finset.sum_eq_zero fun i _ => by
    rw [Measure.smul_apply,ae_iff.mp (h _),smul_zero]

namespace Reservation
open Cyclic

variable {A J I P : Type} {K : P → Type} [∀ v, NormedField (K v)]
    {T : Set P} {g : J → ∀ v, K v} {N : ℕ} {t : ℝ}

def Integral (T : Set P) (p : Space A K) := ∀ v ∈ T, ‖p.2 v‖ ≤ 1

def On (T : Set P) (p : Space A K) :=
  p.1 = 0 ∧ (∀ v, v ∉ T → p.2 v = 0) ∧ Integral T p

def keep (T : Set P) (p : Space A K) : Space A K :=
  (0,fun v => if v ∈ T then p.2 v else 0)

theorem keep_on {p : Space A K} (hp : Integral T p) : On T (keep T p) := by
  refine ⟨rfl,fun v h => if_neg h,?_⟩
  intro v hv
  simpa only [keep,if_pos hv] using hp v hv

theorem keep_fixed (g : J → ∀ v, K v) (i : J) (p : Space A K) :
    gen A T g i * (p-keep T p) = p-keep T p := by
  apply Prod.ext
  · exact one_mul _
  funext v
  by_cases h : v ∈ T <;> simp [keep,gen,h]

theorem preimage_on {p d : Space A K} (hp : On T p)
    (hd : ∀ v, 1 ≤ ‖d.2 v‖) :
    ∃ z : Space A K, On T z ∧ d*z = p := by
  have pos (v : P) := zero_lt_one.trans_le (hd v)
  let z : Space A K := (0,fun v => p.2 v / d.2 v)
  refine ⟨z,⟨rfl,?_,?_⟩,?_⟩
  · intro v hv
    simp [z,hp.2.1 v hv]
  · intro v hv
    change ‖p.2 v / d.2 v‖ ≤ 1
    rw [norm_div,div_le_iff₀ (pos v),one_mul]
    exact (hp.2.2 v hv).trans (hd v)
  apply Prod.ext
  · change d.1*0 = p.1
    rw [mul_zero,hp.1]
  funext v
  exact mul_div_cancel₀ _ (norm_pos_iff.mp (pos v))

variable [Fintype A] [Fintype P] [∀ v, ProperSpace (K v)] [∀ v, MeasurableSpace (K v)]
    [∀ v, BorelSpace (K v)] [∀ v, IsUltrametricDist (K v)]

def Inv (T : Set P) (μ : Measure (Space A K)) :=
  ∀ p, On T p → shiftBy μ p = μ

variable {μ : Measure (Space A K)}

theorem box_inv (c : A → ℂ) (R : A → ℝ) (d : ∀ i, K i) (S : P → ℝ)
    (hS : ∀ i, 0 < S i) (hR : ∀ i, 0 < R i) (large : ∀ v ∈ T, 1 ≤ S v) :
    Inv T (boxLaw c R d S hS) := by
  intro p hp
  rw [boxLaw_shiftBy c R d S hS hR p,hp.1]
  have small (v : P) : ‖p.2 v‖ ≤ S v := by
    by_cases h : v ∈ T
    · exact (hp.2.2 v h).trans (large v h)
    rw [hp.2.1 v h,norm_zero]
    exact (hS v).le
  have same : (fun v => ballLaw (d v-p.2 v) (S v) (hS v)) =
      (fun v => ballLaw (d v) (S v) (hS v)) := by
    funext v
    apply ballLaw_eq
    symm
    apply IsUltrametricDist.closedBall_eq_of_mem
    rw [mem_closedBall,dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg]
    exact small v
  simp only [boxLaw, Pi.zero_apply, sub_zero,same]

omit [∀ v, IsUltrametricDist (K v)] in
theorem Inv.mixture (w : Law I) {ν : I → Measure (Space A K)}
    (h : ∀ i, Inv T (ν i)) : Inv T (Residual.mixture w ν) := by
  intro p hp
  rw [shiftBy_mixture]
  simp only [fun i => h i p hp]

omit [∀ v, IsUltrametricDist (K v)] in
theorem Inv.expand (h : Inv T μ) {d : Space A K} (hd : ∀ v, 1 ≤ ‖d.2 v‖) :
    Inv T (μ.map (fun x => d*x)) := by
  intro p hp
  obtain ⟨z,hz,rfl⟩ := preimage_on hp hd
  calc
    _ = (shiftBy μ z).map (fun x => d*x) := by
      unfold shiftBy
      rw [Measure.map_map (by fun_prop) (by fun_prop),Measure.map_map (by fun_prop) (by fun_prop)]
      simp only [Function.comp_def,mul_sub]
    _ = _ := by rw [h z hz]

variable [Fintype J] [DecidableEq J]

def reservedLaw (T : Set P) (g : J → ∀ v, K v) (N : ℕ) (μ : Measure (Space A K)) :=
  orbitLaw (gen A T g) (offset A T g N) N μ

instance reservedLaw_probability [IsProbabilityMeasure μ] (T : Set P) (g : J → ∀ v, K v)
    (N : ℕ) : IsProbabilityMeasure (reservedLaw T g N μ) := by
  unfold reservedLaw
  infer_instance

omit [∀ v, IsUltrametricDist (K v)] in
theorem reservedLaw_shift [IsProbabilityMeasure μ] (h : Inv T μ)
    (nz : ∀ i v, g i v ≠ 0) (wide : 1 ≤ ((N:ℝ)+2)*t) {p : Space A K}
    (hp : Integral T p) (i : J) :
    TV (2*t) (shiftBy (reservedLaw T g N μ) p)
      ((shiftBy (reservedLaw T g N μ) p).map fun x => gen A T g i*x) := by
  refine orbitLaw_shift _ _ i wide p (keep T p) (keep_fixed g i p) ?_
  intro n
  exact h.expand (d := radiusFactor A T g n) (radiusFactor_lower T g nz n) _ (keep_on hp)

#print axioms box_inv
#print axioms reservedLaw_shift
end Reservation
end ConcreteF.TriEnergy.Residual
