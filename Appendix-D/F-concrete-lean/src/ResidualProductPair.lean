import ResidualProductBox
import ResidualProductMix

/-! # Joining the infinite-place and finite-place blocks -/
open MeasureTheory Set Filter
open scoped Classical ENNReal
noncomputable section
namespace ConcreteF.TriEnergy.Residual

variable {X X' Y Y' I J : Type} [MeasurableSpace X] [MeasurableSpace X']
  [MeasurableSpace Y] [MeasurableSpace Y'] {μ : Measure X} {ν : Measure X'}
  {ρ : Measure Y} {σ : Measure Y'}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure ρ] [IsProbabilityMeasure σ]

theorem map_pair {f : X → Y} {g : X' → Y'} (hf : Measurable f) (hg : Measurable g) :
    (μ.prod ν).map (Prod.map f g) = (μ.map f).prod (ν.map g) :=
  (MeasurePreserving.prod
    (show MeasurePreserving f μ (μ.map f) from ⟨hf,rfl⟩)
    (show MeasurePreserving g ν (ν.map g) from ⟨hg,rfl⟩)).map_eq

theorem TV.prod_map {f : Y → X} {g : Y' → X'} (hf : Measurable f) (hg : Measurable g)
    {b b' : ℝ} (h : TV b μ (ρ.map f)) (h' : TV b' ν (σ.map g)) :
    TV (b+b') (μ.prod ν) ((ρ.prod σ).map (Prod.map f g)) := by
  have p := Measure.isProbabilityMeasure_map (μ := ρ) hf.aemeasurable
  have q := Measure.isProbabilityMeasure_map (μ := σ) hg.aemeasurable
  rw [map_pair hf hg]
  exact h.prod h'

theorem TV.map_prod_map {f f' : Y → X} {g g' : Y' → X'} (hf : Measurable f)
    (hg : Measurable g) (mf : Measurable f') (mg : Measurable g')
    {b b' : ℝ} (h : TV b (ρ.map f) (ρ.map f')) (h' : TV b' (σ.map g) (σ.map g')) :
    TV (b+b') ((ρ.prod σ).map (Prod.map f g)) ((ρ.prod σ).map (Prod.map f' g')) := by
  have p := Measure.isProbabilityMeasure_map (μ := ρ) hf.aemeasurable
  have q := Measure.isProbabilityMeasure_map (μ := σ) hg.aemeasurable
  rw [map_pair hf hg]
  exact TV.prod_map mf mg h h'

def both (F : X × Y → X) (G : X' × Y' → X') (p : (X × X') × (Y × Y')) :=
  (F (p.1.1,p.2.1), G (p.1.2,p.2.2))

theorem LocalRefinement.product {F : X × Y → X} {G : X' × Y' → X'}
    {s : X → I} {r : I → X} {s' : X' → J} {r' : J → X'}
    {a b c a' b' c' : ℝ} (h : LocalRefinement μ ρ F s r a b c)
    (h' : LocalRefinement ν σ G s' r' a' b' c') :
    LocalRefinement (μ.prod ν) (ρ.prod σ) (both F G) (Prod.map s s') (Prod.map r r')
      (a+a') (b+b') (c+c') := by
  have f (x : X) : Measurable (fun y => F (x,y)) :=
    h.measurable.comp (measurable_const.prodMk measurable_id)
  have g (x : X') : Measurable (fun y => G (x,y)) :=
    h'.measurable.comp (measurable_const.prodMk measurable_id)
  constructor
  · exact (h.measurable.comp (measurable_fst.fst.prodMk measurable_snd.fst)).prodMk
      (h'.measurable.comp (measurable_fst.snd.prodMk measurable_snd.snd))
  · rintro ⟨i,j⟩
    have id : {x | Prod.map s s' x = (i,j)} =
        Prod.fst ⁻¹' {x | s x = i} ∩ Prod.snd ⁻¹' {x | s' x = j} := by
      ext ⟨u,v⟩
      simp
    rw [id]
    exact (measurable_fst (h.fibers i)).inter (measurable_snd (h'.fibers j))
  · exact add_nonneg h.nonneg h'.nonneg
  · have p : MeasurePreserving Prod.fst (ρ.prod σ) ρ := measurePreserving_fst
    have q : MeasurePreserving Prod.snd (ρ.prod σ) σ := measurePreserving_snd
    filter_upwards [p.quasiMeasurePreserving.ae h.first, q.quasiMeasurePreserving.ae h'.first]
      with y a b
    exact TV.prod_map (h.measurable.comp (measurable_id.prodMk measurable_const))
      (h'.measurable.comp (measurable_id.prodMk measurable_const)) a b
  · obtain ⟨A,mA,lA,eA⟩ := h.second
    obtain ⟨B,mB,lB,eB⟩ := h'.second
    have p : MeasurePreserving Prod.fst (μ.prod ν) μ := measurePreserving_fst
    have q : MeasurePreserving Prod.snd (μ.prod ν) ν := measurePreserving_snd
    refine ⟨A ×ˢ B,mA.prod mB,?_,?_⟩
    · have sub : (A ×ˢ B)ᶜ ⊆ Prod.fst ⁻¹' Aᶜ ∪ Prod.snd ⁻¹' Bᶜ := by
        intro x bad
        by_cases ha : x.1 ∈ A
        · exact Or.inr (fun hb => bad ⟨ha,hb⟩)
        exact Or.inl ha
      refine (measureReal_mono sub).trans ((measureReal_union_le _ _).trans ?_)
      rw [Measure.real_def, p.measure_preimage mA.compl.nullMeasurableSet,
          Measure.real_def, q.measure_preimage mB.compl.nullMeasurableSet]
      exact add_le_add lA lB
    filter_upwards [p.quasiMeasurePreserving.ae eA,q.quasiMeasurePreserving.ae eB] with x u v
    intro good
    exact TV.map_prod_map (f _) (g _) (f _) (g _) (u good.1) (v good.2)

#print axioms LocalRefinement.product
end ConcreteF.TriEnergy.Residual
