import ResidualProductTotal

/-! # Affine changes of variables for the common box -/
open MeasureTheory Set Metric
open scoped Classical
noncomputable section
namespace ConcreteF.TriEnergy.Residual

variable {A P : Type} [Fintype A] [Fintype P] {K : P → Type}
    [∀ i, NormedField (K i)] [∀ i, ProperSpace (K i)] [∀ i, MeasurableSpace (K i)]
    [∀ i, BorelSpace (K i)]
    (c : A → ℂ) (R : A → ℝ) (d : ∀ i, K i) (S : P → ℝ) (hS : ∀ i, 0 < S i)

theorem boxLaw_map (hR : ∀ i, 0 < R i) (a b : (A → ℂ) × (∀ i, K i))
    (ha : ∀ i, a.1 i ≠ 0) (hf : ∀ i, a.2 i ≠ 0) :
    (boxLaw c R d S hS).map (fun x => a*x+b) =
      boxLaw (fun i => a.1 i*c i+b.1 i) (fun i => ‖a.1 i‖*R i)
        (fun i => a.2 i*d i+b.2 i) (fun i => ‖a.2 i‖*S i)
        (fun i => mul_pos (norm_pos_iff.mpr (hf i)) (hS i)) := by
  have pr : ∀ i, IsProbabilityMeasure (discLaw (c i) (R i)) :=
    fun i => discLaw_probability _ (hR i)
  have ps : ∀ i, IsProbabilityMeasure (discLaw (a.1 i*c i+b.1 i) (‖a.1 i‖*R i)) :=
    fun i => discLaw_probability _ (mul_pos (norm_pos_iff.mpr (ha i)) (hR i))
  have u (i : A) : MeasurePreserving (fun x => a.1 i*x+b.1 i)
      (discLaw (c i) (R i)) (discLaw (a.1 i*c i+b.1 i) (‖a.1 i‖*R i)) :=
    ⟨(measurable_const.mul measurable_id).add measurable_const,discLaw_map _ _ (ha i) (hR i)⟩
  have v (i : P) : MeasurePreserving (fun x => a.2 i*x+b.2 i)
      (ballLaw (d i) (S i) (hS i))
      (ballLaw (a.2 i*d i+b.2 i) (‖a.2 i‖*S i)
        (mul_pos (norm_pos_iff.mpr (hf i)) (hS i))) :=
    ⟨(measurable_const.mul measurable_id).add measurable_const,ballLaw_map _ _ (hf i) (hS i)⟩
  exact ((measurePreserving_pi _ _ u).prod (measurePreserving_pi _ _ v)).map_eq

theorem boxLaw_shiftBy (hR : ∀ i, 0 < R i) (b : (A → ℂ) × (∀ i, K i)) :
    shiftBy (boxLaw c R d S hS) b =
      boxLaw (fun i => c i-b.1 i) R (fun i => d i-b.2 i) S hS := by
  simpa only [shiftBy, Prod.fst_one, Prod.snd_one, Prod.fst_neg, Prod.snd_neg, Pi.one_apply,
    Pi.neg_apply, norm_one, one_mul, sub_eq_add_neg] using
    boxLaw_map c R d S hS hR 1 (-b) (fun _ => one_ne_zero) (fun _ => one_ne_zero)

theorem boxLaw_mul (hR : ∀ i, 0 < R i) (a : (A → ℂ) × (∀ i, K i))
    (ha : ∀ i, a.1 i ≠ 0) (hf : ∀ i, a.2 i ≠ 0) :
    (boxLaw c R d S hS).map (fun x => a*x) =
      boxLaw (fun i => a.1 i*c i) (fun i => ‖a.1 i‖*R i)
        (fun i => a.2 i*d i) (fun i => ‖a.2 i‖*S i)
        (fun i => mul_pos (norm_pos_iff.mpr (hf i)) (hS i)) := by
  simpa only [Prod.fst_zero,Prod.snd_zero,Pi.zero_apply,add_zero] using
    boxLaw_map c R d S hS hR a 0 ha hf

theorem boxLaw_close [∀ i, IsUltrametricDist (K i)]
    {c' : A → ℂ} {R' : A → ℝ} {d' : ∀ i, K i} {δ ε : ℝ}
    (hR : ∀ i, 0 < R i) (hR' : ∀ i, 0 < R' i) (h0 : 0 < δ) (h1 : δ < 1/10)
    (le : 12*Fintype.card A*δ ≤ ε)
    (hc : ∀ i, ‖c i-c' i‖ ≤ δ*R i) (hr : ∀ i, |R i-R' i| ≤ δ*R i)
    (hd : ∀ i, ‖d i-d' i‖ ≤ S i) :
    TV ε (boxLaw c R d S hS) (boxLaw c' R' d' S hS) := by
  have pr : ∀ i, IsProbabilityMeasure (discLaw (c i) (R i)) :=
    fun i => discLaw_probability _ (hR i)
  have ps : ∀ i, IsProbabilityMeasure (discLaw (c' i) (R' i)) :=
    fun i => discLaw_probability _ (hR' i)
  have u (i : A) : TV (12*δ) (discLaw (c i) (R i)) (discLaw (c' i) (R' i)) :=
    fun _ hf hb => discLaw_close (hR i) (hR' i) h0 h1 (hc i) (hr i) hf hb
  have v (i : P) : TV 0 (ballLaw (d i) (S i) (hS i)) (ballLaw (d' i) (S i) (hS i)) := by
    have eq : closedBall (d i) (S i) = closedBall (d' i) (S i) := by
      apply IsUltrametricDist.closedBall_eq_of_mem
      rw [mem_closedBall,dist_eq_norm,norm_sub_rev]
      exact hd i
    rw [ballLaw_eq (hS i) (hS i) eq]
    exact TV.refl _
  apply ((TV.pi u).prod (TV.pi v)).mono
  refine le_trans (le_of_eq ?_) le
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ring

#print axioms boxLaw_map
#print axioms boxLaw_shiftBy
#print axioms boxLaw_close
end ConcreteF.TriEnergy.Residual
