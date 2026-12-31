import ResidualProductPrincipal
import ResidualShift

/-!
# One common reference measure and translation stability for a product of local boxes
-/
open MeasureTheory Set
open scoped Classical
noncomputable section
namespace ConcreteF.TriEnergy.Residual

theorem LocalRefinement.refined {I X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [Fintype I] {μ : Measure X} {ρ : Measure Y}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] {F : X × Y → X} {s : X → I}
    {r : I → X} {a b c : ℝ} (h : LocalRefinement μ ρ F s r a b c) :
    ∃ q : Law I, Atomic μ s q ∧
      TV (b+c+2*a) μ (mixture q (fun i => ρ.map (fun y => F (r i,y)))) := by
  obtain ⟨q,atomic,estimate⟩ := h.refine
  refine ⟨q,atomic,?_⟩
  intro f hf fb
  have m (i : I) : Measurable (fun y => F (r i,y)) :=
    h.measurable.comp (measurable_const.prodMk measurable_id)
  have pr : ∀ i : I, IsProbabilityMeasure (ρ.map (fun y => F (r i,y))) :=
    fun i => Measure.isProbabilityMeasure_map (m i).aemeasurable
  rw [integral_mixture q _ hf fb]
  simp_rw [fun i => integral_map (μ := ρ) (m i).aemeasurable hf.aestronglyMeasurable]
  exact estimate f hf fb

variable {A P : Type} [Fintype A] [Fintype P] {K : P → Type}
    [∀ i, NormedField (K i)] [∀ i, ProperSpace (K i)] [∀ i, MeasurableSpace (K i)]
    [∀ i, BorelSpace (K i)]
    (c : A → ℂ) (R : A → ℝ) (d : ∀ i, K i) (S : P → ℝ) (hS : ∀ i, 0 < S i)

/-- The index set of allowed multipliers need only include the products
of coordinate representatives. It may contain extra indices. -/
theorem boxLaw_split {I : A → Type} {L : P → Type}
    [∀ i, Fintype (I i)] [∀ i, Fintype (L i)] {J : Type}
    {D : J → (A → ℂ) × (∀ i, K i) → (A → ℂ) × (∀ i, K i)}
    {a ε : ℝ} (hR : ∀ i, 0 < R i)
    (e : A → ℝ) (E : P → ℝ) (he : ∀ i, 0 < e i) (hE : ∀ i, 0 < E i)
    (s : ∀ i, ℂ → I i) (r : ∀ i, I i → ℂ)
    (s' : ∀ i, K i → L i) (r' : ∀ i, L i → K i)
    (arch : ∀ i, LocalRefinement (discLaw (c i) (R i)) (discLaw 1 (e i))
      (fun p => p.1*p.2) (s i) (r i) a (12*a) (12*a))
    (fin : ∀ i, LocalRefinement (ballLaw (d i) (S i) (hS i)) (ballLaw 1 (E i) (hE i))
      (fun p => p.1*p.2) (s' i) (r' i) a 0 0)
    (le : (26*Fintype.card A + 2*Fintype.card P)*a ≤ ε)
    (incl : ∀ (u : ∀ i, I i) (v : ∀ i, L i), ∃ j, ∀ x,
      D j x = ((fun i => r i (u i)*x.1 i),fun i => r' i (v i)*x.2 i)) :
    Split ε D (boxLaw c R d S hS) (boxLaw (fun _ => 1) e (fun _ => 1) E hE) := by
  have pr : ∀ i, IsProbabilityMeasure (discLaw (c i) (R i)) :=
    fun i => discLaw_probability _ (hR i)
  have pe : ∀ i, IsProbabilityMeasure (discLaw 1 (e i)) :=
    fun i => discLaw_probability _ (he i)
  have u := LocalRefinement.pi (fun _ p => p.1*p.2) s r arch
  have v := LocalRefinement.pi (fun _ p => p.1*p.2) s' r' fin
  apply (u.product v).split
  · refine le_trans (le_of_eq ?_) le
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    ring
  rintro ⟨i,j⟩
  exact incl i j

theorem discLaw_move (c z : ℂ) {R δ : ℝ} (hr : 0 < R)
    (h0 : 0 < δ) (h1 : δ < 1/10) (hz : ‖z‖ ≤ δ*R) :
    TV (12*δ) (discLaw c R) (shiftBy (discLaw c R) z) := by
  have e : shiftBy (discLaw c R) z = discLaw (c-z) R := by
    simpa only [shiftBy,one_mul,norm_one,sub_eq_add_neg] using
      discLaw_map c (-z) (a := (1:ℂ)) one_ne_zero hr
  rw [e]
  intro f hf fb
  exact discLaw_close hr hr h0 h1 (by rwa [sub_sub_cancel])
    (by rw [sub_self,abs_zero]; exact (norm_nonneg _).trans hz) hf fb

theorem boxLaw_move [∀ i, IsUltrametricDist (K i)]
    {δ ε : ℝ} (hR : ∀ i, 0 < R i) (h0 : 0 < δ) (h1 : δ < 1/10)
    (le : 12*Fintype.card A*δ ≤ ε)
    (z : (A → ℂ) × (∀ i, K i)) (arch : ∀ i, ‖z.1 i‖ ≤ δ*R i) (fin : ∀ i, ‖z.2 i‖ ≤ S i) :
    TV ε (boxLaw c R d S hS) (shiftBy (boxLaw c R d S hS) z) := by
  have pr : ∀ i, IsProbabilityMeasure (discLaw (c i) (R i)) :=
    fun i => discLaw_probability _ (hR i)
  have u := TV.pi_map (F := fun (i : A) (x : ℂ) => x-z.1 i)
    (ρ := fun i => discLaw (c i) (R i))
    (fun _ => measurable_id.sub measurable_const)
    (fun i => discLaw_move (c i) (z.1 i) (hR i) h0 h1 (arch i))
  have f (i : P) : TV 0 (ballLaw (d i) (S i) (hS i))
      ((ballLaw (d i) (S i) (hS i)).map (fun x => x-z.2 i)) := by
    have m := ballLaw_shift (c := d i) (b := -z.2 i) (hS i) (by rw [norm_neg]; exact fin i)
    simp_rw [sub_eq_add_neg,m]
    exact TV.refl _
  have v := TV.pi_map (F := fun (i : P) (x : K i) => x-z.2 i)
    (fun _ => measurable_id.sub measurable_const) f
  have close := TV.prod_map
    (show Measurable (fun (x : A → ℂ) i => x i-z.1 i) from measurable_id.sub measurable_const)
    (show Measurable (fun (x : ∀ i, K i) i => x i-z.2 i) from measurable_id.sub measurable_const)
    u v
  apply close.mono
  refine le_trans (le_of_eq ?_) le
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ring

#print axioms LocalRefinement.refined
#print axioms boxLaw_split
#print axioms boxLaw_move
end ConcreteF.TriEnergy.Residual
