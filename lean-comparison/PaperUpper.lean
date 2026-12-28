import FullProof
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical RealInnerProductSpace Function
noncomputable section
namespace RationalSections.Blocks
open LabelHeight Disc Motion Compactness Rooted IntegralHesse

/-- Use d = δ / 2 with the same η, θ, h as in the paper. -/
theorem upper_arithmetic {δ : ℝ} (p : 0 < δ) (l : δ ≤ 1 / 12) :
    4374 * totalCharge (δ/2) (δ^2) (δ^3) (δ^4) ≤ 3024 * 290 * δ := by
  have e : totalCharge (δ/2) (δ^2) (δ^3) (δ^4) =
      152*δ + 72*δ^2 + 100*δ^3 := by
    unfold totalCharge chargeRatio
    field_simp
    ring
  rw [e]
  have a := mul_le_mul_of_nonneg_left l p.le
  have b := mul_le_mul_of_nonneg_left l (sq_nonneg δ)
  linarith

variable {k : Type*} [NormedField k] [Countable k]
    {I : Type*} {K : I → Type*}
    [∀ i, NormedField (K i)] [∀ i, MeasurableSpace (K i)]
    [∀ i, BorelSpace (K i)] [∀ i, ProperSpace (K i)]
    (R : ∀ i, RingLaw (K i)) (ι : ∀ i, k →+* K i)
    {U : Universe k} {S : I → Set (ColorSpace k)}
    (F : ∀ i, Readout U (S i) (ι i)) {z : k} {δ : ℝ}

/-- Proposition 4.8 in the local observation model. The index type can be infinite.
    Weak approximation, disjointness and the readouts give the list bounds and
    the local rules. The w parameters are the non-unit probabilities 1/q. -/
theorem paper_upper (dense : ∀ B : Finset I,
      DenseRange fun a => fun i : B => ι i.val a)
    (each : ∀ i, DenseRange (ι i))
    (ms : ∀ i, MeasurableSet (S i)) (dj : Pairwise (Disjoint on S))
    (ball : ∀ i t, t ∈ (R i).O ↔ ‖t‖ ≤ 1)
    (hz : z^3 = 1) (ne : z ≠ 1)
    (p : 0 < δ) (l : δ ≤ 1 / 12)
    (w : ∀ i, (R i).w ≤ 1/24)
    (small : ∀ i, 2^16*(R i).w ≤ δ^40) :
    let C := fun i => integral_model (ι i z)
    let M := fun i => ∫ a, local_mass (F i) (project (C i) a) ∂draw (R i) (C i)
    Summable M ∧ ∑' i, M i ≤ 3024 * 290 * δ := by
  intro C M
  have nn : 0 ≤ M := by
    intro i
    exact integral_nonneg (fun _ => measureReal_nonneg)
  have bound (B : Finset I) : ∑ i ∈ B, M i ≤ 3024 * 290 * δ := by
    have disj : Pairwise (Disjoint on (fun i : B => S i.val)) :=
      fun _ _ h => dj (Subtype.val_injective.ne h)
    have rule := list_rules (fun i : B => ι i.val) (dense B)
      (fun i => ms i.val) disj (fun i => F i.val)
    have prob (i : I) : IsProbabilityMeasure (draw (R i) (C i)) := by
      have h : (ι i z)^3 = 1 := by rw [← map_pow,hz,map_one]
      have e : ι i z ≠ 1 := by rw [← map_one (ι i)]; exact (ι i).injective.ne ne
      exact draw_prob (R i) (C i) (col_primitive h e (R i) (ball i)) (w i)
    have int (i : B) : Integrable
        (fun a => local_mass (F i.val) (project (C i.val) a)) (draw (R i.val) (C i.val)) := by
      have := prob i.val
      refine Integrable.of_bound (local_mass_measurable (F i.val)
        (project_meas (C i.val))).aestronglyMeasurable ((Fintype.card Hesse:ℝ)^2) ?_
      filter_upwards with a
      rw [Real.norm_of_nonneg (show 0 ≤ local_mass _ _ from measureReal_nonneg)]
      let v (j : B) : Hesse → Line (K j.val) :=
        if h : j = i then h.symm ▸ project (C i.val) a else fun _ => 0
      have e : v i = project (C i.val) a := by simp [v]
      have total := (lists (fun j : B => ι j.val) (dense B)
        (fun j => ms j.val) disj (fun j => F j.val) v).1
      have one : (U.μ.restrict (S i.val)) {x | usesThree (fun m => (F i.val).g (v i m,x))}
          ≤ cost_lists (fun j : B => ι j.val) (fun j => F j.val) v :=
        Finset.single_le_sum (f := fun j : B => (U.μ.restrict (S j.val))
          {x | usesThree (fun m => (F j.val).g (v j m,x))}) (fun _ _ => zero_le) (Finset.mem_univ i)
      rw [e] at one
      apply ENNReal.toReal_le_of_le_ofReal (sq_nonneg _)
      apply le_trans _ (one.trans total)
      exact measure_mono (fun x hx => ⟨odd_uses hx.1,odd_uses hx.2.1,odd_uses hx.2.2⟩)
    have a : δ^2 ≤ δ/2 := by nlinarith
    have e : δ^3 ≤ (1:ℝ)/2 := by
      have t := pow_le_pow_left₀ p.le l 3
      norm_num at t
      linarith
    have u : δ^4 ≤ δ^3 := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (by positivity) (by linarith)
    rw [← Finset.sum_attach B M]
    exact (upper_mass (fun i : B => R i.val) (fun i : B => ι i.val)
      (fun i => F i.val) rule (fun i => w i.val) (δ/2) (δ^2) (δ^3) (δ^4)
      (by positivity) (by linarith) (by positivity) (by positivity) e (by positivity)
      (fun i => ball i.val) (fun i => rules_at (R i.val) (F i.val) (each i.val)) a u
      (fun i => by rw [← pow_mul]; exact small i.val) hz ne (fun i => prob i.val) int).trans
        (upper_arithmetic p l)
  exact ⟨summable_of_sum_le nn bound, Real.tsum_le_of_sum_le nn bound⟩

#print axioms upper_arithmetic
#print axioms paper_upper
end RationalSections.Blocks
