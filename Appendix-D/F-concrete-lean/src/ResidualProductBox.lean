import ResidualProduct

/-!
# A finite product refinement from coordinate tests

A single box at each place can approximate every box in a prescribed
family, using the same finite set of multipliers. All bounds are obtained
before selecting the weights of the final mixture.
-/
open MeasureTheory Set Filter
open scoped Classical ENNReal
noncomputable section
namespace ConcreteF.TriEnergy.Residual

section
variable {X Y I : Type} [MeasurableSpace X] [MeasurableSpace Y]

/-- Coordinate inputs for a reference box. The map s can be shared across
different starting measures. The admissible centers of the finite
approximating family are specified by r. -/
structure LocalRefinement (μ : Measure X) (ρ : Measure Y)
    (F : X × Y → X) (s : X → I) (r : I → X) (a b c : ℝ) : Prop where
  measurable : Measurable F
  fibers : Fibers s
  nonneg : 0 ≤ c
  first : ∀ᵐ y ∂ρ, TV b μ (μ.map fun x => F (x,y))
  second : ∃ G : Set X, MeasurableSet G ∧ μ.real Gᶜ ≤ a ∧
    ∀ᵐ x ∂μ, x ∈ G → TV c (ρ.map fun y => F (x,y)) (ρ.map fun y => F (r (s x),y))

theorem LocalRefinement.refine [Fintype I] {μ : Measure X} {ρ : Measure Y}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] {F : X × Y → X} {s : X → I}
    {r : I → X} {a b c : ℝ} (h : LocalRefinement μ ρ F s r a b c) :
    ∃ q : Law I, Atomic μ s q ∧
      ∀ f : X → ℝ, Measurable f → (∀ x, |f x| ≤ 1) →
        |(∫ x, f x ∂μ) - q.eval (fun i => ∫ y, f (F (r i,y)) ∂ρ)| ≤ b+c+2*a := by
  obtain ⟨G,hG,loss,second⟩ := h.second
  exact refinement h.measurable h.fibers r hG loss h.nonneg h.first second

end

variable {P : Type} [Fintype P] {X Y : P → Type} [∀ i, MeasurableSpace (X i)]
  [∀ i, MeasurableSpace (Y i)] {μ : ∀ i, Measure (X i)}
  {ρ : ∀ i, Measure (Y i)} [∀ i, IsProbabilityMeasure (μ i)]
  [∀ i, IsProbabilityMeasure (ρ i)]

theorem TV.pi_map {F : ∀ i, Y i → X i} (m : ∀ i, Measurable (F i))
    {b : P → ℝ} (h : ∀ i, TV (b i) (μ i) ((ρ i).map (F i))) :
    TV (∑ i, b i) (Measure.pi μ)
      ((Measure.pi ρ).map (fun y i => F i (y i))) := by
  have pr : ∀ i, IsProbabilityMeasure ((ρ i).map (F i)) :=
    fun i => Measure.isProbabilityMeasure_map (m i).aemeasurable
  rw [Measure.pi_map_pi (μ := ρ) (f := F) (fun i => (m i).aemeasurable)]
  exact TV.pi h

theorem TV.map_pi_map {F G : ∀ i, Y i → X i} (m : ∀ i, Measurable (F i))
    (n : ∀ i, Measurable (G i))
    {b : P → ℝ} (h : ∀ i, TV (b i) ((ρ i).map (F i)) ((ρ i).map (G i))) :
    TV (∑ i, b i) ((Measure.pi ρ).map (fun y i => F i (y i)))
      ((Measure.pi ρ).map (fun y i => G i (y i))) := by
  have pr : ∀ i, IsProbabilityMeasure ((ρ i).map (F i)) :=
    fun i => Measure.isProbabilityMeasure_map (m i).aemeasurable
  rw [Measure.pi_map_pi (μ := ρ) (f := F) (fun i => (m i).aemeasurable)]
  exact TV.pi_map n h

theorem pi_ae_coordinates {U : ∀ i, X i → Prop} (h : ∀ i, ∀ᵐ x ∂μ i, U i x) :
    ∀ᵐ x ∂Measure.pi μ, ∀ i, U i (x i) :=
  ae_all_iff.mpr fun i => (measurePreserving_eval μ i).quasiMeasurePreserving.ae (h i)

theorem pi_exception {G : ∀ i, Set (X i)} (g : ∀ i, MeasurableSet (G i))
    {a : P → ℝ} (err : ∀ i, (μ i).real (G i)ᶜ ≤ a i) :
    (Measure.pi μ).real {x | ∀ i, x i ∈ G i}ᶜ ≤ ∑ i, a i := by
  let bad (i : P) := Function.eval i ⁻¹' (G i)ᶜ
  have e : {x : ∀ i, X i | ∀ i, x i ∈ G i}ᶜ = ⋃ i, bad i := by
    ext x
    simp [bad]
  rw [e]
  apply (measureReal_iUnion_fintype_le bad).trans
  apply Finset.sum_le_sum
  intro i _
  have m : (Measure.pi μ) (bad i) = μ i (G i)ᶜ :=
    (measurePreserving_eval μ i).measure_preimage (g i).compl.nullMeasurableSet
  rw [Measure.real_def,m]
  exact err i

theorem LocalRefinement.pi {I : P → Type}
    (F : ∀ i, X i × Y i → X i)
    (s : ∀ i, X i → I i) (r : ∀ i, I i → X i)
    {a b c : P → ℝ} (h : ∀ i, LocalRefinement (μ i) (ρ i) (F i) (s i) (r i) (a i) (b i) (c i)) :
    LocalRefinement (Measure.pi μ) (Measure.pi ρ)
      (fun p i => F i (p.1 i, p.2 i)) (fun x i => s i (x i)) (fun l i => r i (l i))
      (∑ i, a i) (∑ i, b i) (∑ i, c i) := by
  choose G g err right using fun i => (h i).second
  have mf := fun i => (h i).measurable
  have hs := fun i => (h i).fibers
  have left := fun i => (h i).first
  let f (p : (∀ i, X i) × (∀ i, Y i)) := fun i => F i (p.1 i,p.2 i)
  have m : Measurable f := measurable_pi_lambda _ fun i => (mf i).comp
    (((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd))
  have hs' : Fibers (fun (x : ∀ i, X i) i => s i (x i)) := by
    intro t
    change MeasurableSet {x : ∀ i, X i | (fun i => s i (x i)) = t}
    rw [show {x : ∀ i, X i | (fun i => s i (x i)) = t} = ⋂ i, {x : ∀ i, X i | s i (x i) = t i} by
      ext; simp [funext_iff]]
    exact MeasurableSet.iInter fun i => (measurable_pi_apply i) (hs i (t i))
  have mg : MeasurableSet {x : ∀ i, X i | ∀ i, x i ∈ G i} := by
    rw [show {x : ∀ i, X i | ∀ i, x i ∈ G i} = ⋂ i, {x | x i ∈ G i} by ext; simp]
    exact MeasurableSet.iInter fun i => (measurable_pi_apply i) (g i)
  refine ⟨m,hs',Finset.sum_nonneg (fun i _ => (h i).nonneg),?_,⟨_,mg,pi_exception g err,?_⟩⟩
  · filter_upwards [pi_ae_coordinates left] with y hy
    exact TV.pi_map (F := fun i x => F i (x,y i))
      (fun i => (mf i).comp (measurable_id.prodMk measurable_const)) hy
  · filter_upwards [pi_ae_coordinates right] with x hx
    intro good
    exact TV.map_pi_map (F := fun i y => F i (x i,y))
      (G := fun i y => F i (r i (s i (x i)), y))
      (fun i => (mf i).comp (measurable_const.prodMk measurable_id))
      (fun i => (mf i).comp (measurable_const.prodMk measurable_id))
      (fun i => hx i (good i))

#print axioms TV.pi_map
#print axioms LocalRefinement.pi
#print axioms LocalRefinement.refine
end ConcreteF.TriEnergy.Residual
