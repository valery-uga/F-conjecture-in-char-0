import ResidualProductAffine

/-! # Near-identity dilations and atom bounds before constructing the sampled laws -/
open MeasureTheory Set Metric
open scoped Classical
noncomputable section
namespace ConcreteF.TriEnergy.Residual

theorem mixture_mass_le {I X : Type} [MeasurableSpace X]
    (p : Law I) (μ : I → Measure X) [∀ i, IsProbabilityMeasure (μ i)]
    {B : Set X} {ε : ℝ} (h : ∀ i, (μ i).real B ≤ ε) :
    (mixture p μ).real B ≤ ε := by
  have hn (i : p.idx) : (ENNReal.ofReal (p.p i) • μ (p.point i)) B ≠ ⊤ := by
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  rw [Measure.real_def,mixture,Measure.finsetSum_apply,
    ENNReal.toReal_sum (fun i _ => hn i)]
  calc
    _ = p.eval (fun i => (μ i).real B) := by
      unfold Law.eval ConcreteF.Final.wgt
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (p.valid.nn i)]
      rfl
    _ ≤ p.eval (fun _ => ε) := p.mono h
    _ = ε := p.const _

variable {A P : Type} [Fintype A] [Fintype P] {K : P → Type}
    [∀ i, NormedField (K i)] [∀ i, ProperSpace (K i)] [∀ i, MeasurableSpace (K i)]
    [∀ i, BorelSpace (K i)]
    (c : A → ℂ) (R : A → ℝ) (d : ∀ i, K i) (S : P → ℝ) (hS : ∀ i, 0 < S i)

theorem boxLaw_mass {k : Type} {r : (A → ℂ) × (∀ i, K i) → k} {δ : ℝ}
    (hR : ∀ i, 0 < R i) (h0 : 0 ≤ δ) (h1 : δ ≤ 1)
    (i : A) (j : k → ℂ) (fr : ∀ x, ‖x.1 i - j (r x)‖ ≤ δ*R i) (l : k) :
    (boxLaw c R d S hS).real {x | r x = l} ≤ δ := by
  have u : ∀ i, IsProbabilityMeasure (discLaw (c i) (R i)) :=
    fun i => discLaw_probability _ (hR i)
  have m : MeasurePreserving Prod.fst (boxLaw c R d S hS)
      (Measure.pi (fun i => discLaw (c i) (R i))) := measurePreserving_fst
  have n := (measurePreserving_eval (fun i => discLaw (c i) (R i)) i).comp m
  have sub : {x | r x = l} ⊆ (Function.eval i ∘ Prod.fst) ⁻¹' closedBall (j l) (δ*R i) := by
    intro x hx
    change r x = l at hx
    change x.1 i ∈ closedBall (j l) (δ*R i)
    rw [mem_closedBall,dist_eq_norm,← hx]
    exact fr x
  refine (measureReal_mono sub).trans ?_
  rw [Measure.real_def,n.measure_preimage measurableSet_closedBall.nullMeasurableSet]
  exact discLaw_small_at _ _ (hR i) h0 h1

theorem boxLaw_near_one [∀ i, IsUltrametricDist (K i)]
    {δ ε : ℝ} (hR : ∀ i, 0 < R i) (h0 : 0 < δ) (h1 : δ < 1/10)
    (le : 12*Fintype.card A*δ ≤ ε)
    (a : (A → ℂ) × (∀ i, K i))
    (arch : ∀ i, ‖a.1 i-1‖ * (‖c i‖+R i) ≤ δ*R i)
    (unit : ∀ i, ‖a.2 i-1‖ < 1)
    (fin : ∀ i, ‖a.2 i-1‖ * ‖d i‖ ≤ S i) :
    TV ε (boxLaw c R d S hS) ((boxLaw c R d S hS).map (fun x => a*x)) := by
  have pr : ∀ i, IsProbabilityMeasure (discLaw (c i) (R i)) :=
    fun i => discLaw_probability _ (hR i)
  have g (i : A) : TV (12*δ) (discLaw (c i) (R i))
      ((discLaw (c i) (R i)).map (fun x => a.1 i*x)) :=
    fun _ hf hb => discLaw_near_one (hR i) h0 h1 (arch i) hf hb
  have u := TV.pi_map (F := fun (i : A) (x : ℂ) => a.1 i*x)
    (fun _ => measurable_const.mul measurable_id) g
  have f (i : P) : TV 0 (ballLaw (d i) (S i) (hS i))
      ((ballLaw (d i) (S i) (hS i)).map (fun x => a.2 i*x)) := by
    have m := ballLaw_small_motion (b := 0) (hS i) (unit i) (fin i)
      (by rw [norm_zero]; exact (hS i).le)
    simp only [add_zero] at m
    rw [m]
    exact TV.refl _
  have v := TV.pi_map (F := fun (i : P) (x : K i) => a.2 i*x)
    (fun _ => measurable_const.mul measurable_id) f
  have close := TV.prod_map
    (show Measurable (fun (x : A → ℂ) i => a.1 i*x i) from measurable_const.mul measurable_id)
    (show Measurable (fun (x : ∀ i, K i) i => a.2 i*x i) from measurable_const.mul measurable_id)
    u v
  apply close.mono
  refine le_trans (le_of_eq ?_) le
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ring

#print axioms mixture_mass_le
#print axioms boxLaw_mass
#print axioms boxLaw_near_one
end ConcreteF.TriEnergy.Residual
