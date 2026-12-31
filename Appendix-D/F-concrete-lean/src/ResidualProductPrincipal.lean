import ResidualProductCells
import ResidualRealize

/-! # Principal change of variables on a product of local boxes -/
open MeasureTheory Set Metric
open scoped Classical
noncomputable section
namespace ConcreteF.TriEnergy.Residual

variable {A P : Type} [Fintype A] [Fintype P] {K : P → Type}
    [∀ i, NormedField (K i)] [∀ i, ProperSpace (K i)] [∀ i, MeasurableSpace (K i)]
    [∀ i, BorelSpace (K i)]
    (c : A → ℂ) (R : A → ℝ) (d : ∀ i, K i) (S : P → ℝ) (hS : ∀ i, 0 < S i)

theorem boxLaw_supported (hR : ∀ i, 0 < R i) :
    ∀ᵐ x ∂boxLaw c R d S hS,
      x ∈ Set.univ.pi (fun i => closedBall (c i) (R i)) ×ˢ
          Set.univ.pi (fun i => closedBall (d i) (S i)) := by
  have pr : ∀ i, IsProbabilityMeasure (discLaw (c i) (R i)) :=
    fun i => discLaw_probability _ (hR i)
  have u : MeasurePreserving Prod.fst (boxLaw c R d S hS)
      (Measure.pi (fun i => discLaw (c i) (R i))) := measurePreserving_fst
  have v : MeasurePreserving Prod.snd (boxLaw c R d S hS)
      (Measure.pi (fun i => ballLaw (d i) (S i) (hS i))) := measurePreserving_snd
  filter_upwards [u.quasiMeasurePreserving.ae
      (pi_ae_coordinates (fun i => discLaw_supported (c i) (R i))),
    v.quasiMeasurePreserving.ae
      (pi_ae_coordinates (fun i => ballLaw_supported (d i) (hS i)))] with x hx hy
  exact ⟨fun i _ => hx i,fun i _ => hy i⟩

theorem boxLaw_finiteSamples {k : Type} {r : (A → ℂ) × (∀ i, K i) → k}
    (hR : ∀ i, 0 < R i) (fin : ∀ B, IsCompact B → (r '' B).Finite) :
    FiniteSamples (boxLaw c R d S hS) r :=
  ⟨_,boxLaw_supported c R d S hS hR,fin _
    ((isCompact_univ_pi fun _ => isCompact_closedBall _ _).prod
      (isCompact_univ_pi fun _ => isCompact_closedBall _ _))⟩

variable {k : Type} [Field k] [Countable k] {Λ : AddSubgroup k}
    {j : k →+ (A → ℂ) × (∀ i, K i)} {r : (A → ℂ) × (∀ i, K i) → k}
    {p : (A → ℂ) × (∀ i, K i) → (A → ℂ) × (∀ i, K i)}
    {a : k} {q : Law k} {δ t : ℝ}

theorem boxLaw_principal [∀ i, IsUltrametricDist (K i)]
    (hR : ∀ i, 0 < R i) (h0 : 0 ≤ δ) (h1 : δ ≤ 1/2) (ht : 8*Fintype.card A*δ ≤ t)
    (ha : a ≠ 0) (first : Cells Λ j r) (second : Cells Λ j (fun x => a⁻¹ * r (p x)))
    (rep : Atomic (boxLaw c R d S hS) r q)
    (fin : FiniteSamples (boxLaw c R d S hS) (fun x => a⁻¹ * r (p x)))
    (fr : ∀ x i, ‖x.1 i - (j (r x)).1 i‖ ≤ δ*R i)
    (fs : ∀ x i, ‖x.1 i - (j (a⁻¹ * r (p x))).1 i‖ ≤ δ*R i)
    (gr : ∀ x i, ‖x.2 i - (j (r x)).2 i‖ ≤ S i)
    (gs : ∀ x i, ‖x.2 i - (j (a⁻¹ * r (p x))).2 i‖ ≤ S i) :
    Scale.Principal t (boxLaw c R d S hS) r a p := by
  have pr := boxLaw_probability c R d S hS hR
  obtain ⟨q',rep'⟩ := fin.realize second.fibers
  have close := boxLaw_compare c R d S hS hR h0 h1 first second rep rep' fr fs gr gs
  intro f hf
  have est := close_symm close (fun x => f (a*x)) (fun x => hf _)
  rw [rep' _,rep _] at est
  simpa only [mul_inv_cancel_left₀ ha] using est.trans ht

#print axioms boxLaw_finiteSamples
#print axioms boxLaw_principal
end ConcreteF.TriEnergy.Residual
