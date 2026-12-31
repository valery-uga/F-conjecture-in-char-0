import FROdd
import FRMomTests
import FRBad

/-!
# The regular contribution, summed over all finite places

The finite samples at different places may be arbitrarily correlated.
The only hypothesis on their joint law is the single-coordinate estimate
DrawLaw at each place. The four input error bounds are summed once.
-/

open RationalSections.Compactness RationalSections.Rooted
open scoped Classical BigOperators
noncomputable section
namespace ConcreteF.Final

/-- The one-ring cost using the three deterministic list bounds and
a bound of 8e on the mass of every forbidden star. -/
def sampleCost (d η θ h n m T3 Tn Tl e : ℝ) : ℝ :=
  2592 * oddCost d η θ h (T3/6) (8*Tn/n^3) (4*Tl/m^2) (2^14 * (h^9)⁻¹ * e)

theorem sampleCost_mono {d η θ h n m : ℝ}
    (hd : 0 ≤ d) (ha : 0 ≤ η) (ht : 0 ≤ θ) (hh : 0 ≤ h)
    (hn : 0 < n) (hm : 0 < m)
    {x y z t x' y' z' t' : ℝ} (ax : x ≤ x') (ay : y ≤ y') (az : z ≤ z') (at' : t ≤ t') :
    sampleCost d η θ h n m x y z t ≤ sampleCost d η θ h n m x' y' z' t' := by
  unfold sampleCost oddCost
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
  · exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ay (by norm_num)) (by positivity))
      (by norm_num)
  · exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ax (by norm_num))
      (by positivity)
  · exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left az (by norm_num)) (by positivity))
      (by norm_num)
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left at' (by positivity)) (by norm_num)

variable {V A I : Type*} [Fintype V] [Fintype A] [Fintype I]

theorem sampleCost_sum (d η θ h n m : ℝ) (T3 Tn Tl e : V → ℝ) :
    (∑ v, sampleCost d η θ h n m (T3 v) (Tn v) (Tl v) (e v)) =
    sampleCost d η θ h n m (∑ v, T3 v) (∑ v, Tn v) (∑ v, Tl v) (∑ v, e v) := by
  simp only [sampleCost, oddCost, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]

theorem one_ring_cost {R : Type*} [CommRing R] [Fintype R]
    (X : A → Hesse → Pt R) (law : DrawLaw X)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (χ : I → Coloring R)
    {d η θ h T3 Tn Tl e : ℝ} {N M : ℕ}
    (hd : 0 < d) (ha : 0 < η) (ht : 0 ≤ θ) (hh : 0 < h)
    (had : η ≤ d) (hht : h ≤ θ) (h1 : h ≤ 1)
    (hr : 2^16*nonunitRate R ≤ h^10)
    (hN : 0 < N) (hM : 0 < M) (hdN : d ≤ 1/(N:ℝ)) (htM : θ ≤ 1/(M:ℝ))
    (nn3 : 0 ≤ T3) (nnn : 0 ≤ Tn) (nnl : 0 ≤ Tl) (nne : 0 ≤ e)
    (tests : SampleTests w χ N M T3 Tn Tl e) :
    (𝔼 a, mass w (fun i => oddGood (χ i) (X a))) ≤
      sampleCost d η θ h N M T3 Tn Tl e := by
  have hp : nonunitRate R ≤ 1/2 := by
    have hm : h^10 ≤ 1 := pow_le_one₀ hh.le h1
    linarith
  apply odd_bound law w hw χ hd ha ht hh had hht hp
    (by positivity) (by positivity) (by positivity) (by positivity)
  intro p
  exact oddMoments_of_samples w hw χ hN hM hdN htM tests p
    (bad_bound w hw _ hh h1 hr nne (tests.starTest p))

variable {R : V → Type*} [∀ v, CommRing (R v)] [∀ v, Fintype (R v)]

theorem odd_aggregate_general (X : ∀ v, A → Hesse → Pt (R v))
    (law : ∀ v, DrawLaw (X v)) (wt : V → I → ℝ) (hw : ∀ v i, 0 ≤ wt v i)
    (χ : ∀ v, I → Coloring (R v)) (T3 Tn Tl e : V → ℝ)
    {d η θ h : ℝ} {N M : ℕ}
    (hd : 0 < d) (ha : 0 < η) (ht : 0 ≤ θ) (hh : 0 < h)
    (had : η ≤ d) (hht : h ≤ θ) (h1 : h ≤ 1)
    (hr : ∀ v, 2^16*nonunitRate (R v) ≤ h^10)
    (hN : 0 < N) (hM : 0 < M) (hdN : d ≤ 1/(N:ℝ)) (htM : θ ≤ 1/(M:ℝ))
    (nn3 : ∀ v, 0 ≤ T3 v) (nnn : ∀ v, 0 ≤ Tn v)
    (nnl : ∀ v, 0 ≤ Tl v) (nne : ∀ v, 0 ≤ e v)
    (tests : ∀ v, SampleTests (wt v) (χ v) N M (T3 v) (Tn v) (Tl v) (e v)) :
    (𝔼 a, ∑ v, mass (wt v) (fun i => oddGood (χ v i) (X v a))) ≤
    sampleCost d η θ h N M (∑ v, T3 v) (∑ v, Tn v) (∑ v, Tl v) (∑ v, e v) := by
  rw [Finset.expect_sum_comm, ← sampleCost_sum]
  apply Finset.sum_le_sum
  intro v _
  exact one_ring_cost (X v) (law v) (wt v) (hw v) (χ v)
    hd ha ht hh had hht h1 (hr v) hN hM hdN htM
    (nn3 v) (nnn v) (nnl v) (nne v) (tests v)

set_option exponentiation.threshold 2048
set_option maxRecDepth 4096

theorem regular_arithmetic :
    sampleCost (1/2^20) (1/2^40) (1/2^60) (1/2^80)
      ((2^20 : ℕ) : ℝ) ((2^60 : ℕ) : ℝ)
      2 (9*((2:ℝ)^20)^2) (4*(2:ℝ)^60) (1/2^900) ≤ 42/100 := by
  norm_num [sampleCost,oddCost]

theorem odd_aggregate (X : ∀ v, A → Hesse → Pt (R v))
    (law : ∀ v, DrawLaw (X v)) (wt : V → I → ℝ) (hw : ∀ v i, 0 ≤ wt v i)
    (χ : ∀ v, I → Coloring (R v)) (T3 Tn Tl e : V → ℝ)
    (hr : ∀ v, nonunitRate (R v) ≤ 1/2^816)
    (nn3 : ∀ v, 0 ≤ T3 v) (nnn : ∀ v, 0 ≤ Tn v)
    (nnl : ∀ v, 0 ≤ Tl v) (nne : ∀ v, 0 ≤ e v)
    (s3 : ∑ v, T3 v ≤ 2)
    (sn : ∑ v, Tn v ≤ 9*((2:ℝ)^20)^2)
    (sl : ∑ v, Tl v ≤ 4*(2:ℝ)^60)
    (se : ∑ v, e v ≤ 1/2^900)
    (tests : ∀ v, SampleTests (wt v) (χ v) (2^20) (2^60) (T3 v) (Tn v) (Tl v) (e v)) :
    (𝔼 a, ∑ v, mass (wt v) (fun i => oddGood (χ v i) (X v a))) ≤ 42/100 := by
  have hr' (v : V) : 2^16*nonunitRate (R v) ≤ ((1:ℝ)/2^80)^10 := by
    exact (mul_le_mul_of_nonneg_left (hr v) (by norm_num : (0:ℝ) ≤ 2^16)).trans
      (by norm_num)
  refine le_trans
    (odd_aggregate_general X law wt hw χ T3 Tn Tl e
      (d := 1/2^20) (η := 1/2^40) (θ := 1/2^60) (h := 1/2^80)
      (N := 2^20) (M := 2^60) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hr' (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) nn3 nnn nnl nne tests) ?_
  refine le_trans ?_ regular_arithmetic
  exact sampleCost_mono (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) s3 sn sl se

#print axioms one_ring_cost
#print axioms odd_aggregate_general
#print axioms regular_arithmetic
#print axioms odd_aggregate

end ConcreteF.Final
