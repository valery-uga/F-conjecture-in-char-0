import ResidualCells
import ResidualProductPair

/-!
# Internal translation invariance of product boxes

A partial translation of a box is measure preserving on its domain of
definition. This formulation allows products without integrating
arbitrary sections of a translated set.
-/
open MeasureTheory Set Filter
open scoped Classical ENNReal
noncomputable section
namespace ConcreteF.TriEnergy.Residual.UniformOn

section
variable {X Y : Type} [MeasurableSpace X] [AddCommGroup X]
    [MeasurableSpace Y] [AddCommGroup Y]
    {μ : Measure X} {ν : Measure Y} {B : Set X} {C : Set Y}

def domain (B : Set X) (a : X) := {x | x ∈ B ∧ x+a ∈ B}

theorem preserves [MeasurableAdd X] (h : UniformOn μ B) (mB : MeasurableSet B)
    (a : X) :
    MeasurePreserving (fun x => x+a)
      (μ.restrict (domain B a)) (μ.restrict (domain B (-a))) := by
  have meas (b : X) : Measurable (fun x => x+b) := measurable_id.add_const _
  have dom (b : X) : MeasurableSet (domain B b) := mB.inter (meas b mB)
  refine ⟨meas a,?_⟩
  ext t mt
  rw [Measure.map_apply (meas a) mt, Measure.restrict_apply (meas a mt), Measure.restrict_apply mt]
  refine h _ _ ((meas a mt).inter (dom a)) (mt.inter (dom _))
    (fun _ u => u.2.1) (fun _ u => u.2.1) a ?_
  ext z
  constructor
  · rintro ⟨x,⟨xt,xb,xa⟩,rfl⟩
    exact ⟨xt,xa,by simpa only [add_neg_cancel_right] using xb⟩
  rintro ⟨zt,zb,za⟩
  refine ⟨z + -a,?_,neg_add_cancel_right _ _⟩
  change (z + -a + a ∈ t) ∧ z + -a ∈ B ∧ z + -a + a ∈ B
  rw [neg_add_cancel_right]
  exact ⟨zt,za,zb⟩

theorem of_preserves
    (h : ∀ a : X, MeasurePreserving (fun x => x+a)
      (μ.restrict (domain B a)) (μ.restrict (domain B (-a)))) :
    UniformOn μ B := by
  intro s t ms mt sb tb a st
  have eq : (fun x => x+a) ⁻¹' t = s := by
    rw [← st]
    exact Set.preimage_image_eq _ (add_left_injective a)
  have src : s ⊆ domain B a := fun x hx => ⟨sb hx,
    tb (show x+a ∈ t by rw [←st]; exact mem_image_of_mem _ hx)⟩
  have dst : t ⊆ domain B (-a) := by
    intro x hx
    refine ⟨tb hx,?_⟩
    rw [← st] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    simpa only [add_neg_cancel_right] using sb hy
  have p := (h a).measure_preimage mt.nullMeasurableSet
  rwa [eq,Measure.restrict_apply ms,Measure.restrict_apply mt,
    inter_eq_self_of_subset_left src,inter_eq_self_of_subset_left dst] at p

theorem prod [MeasurableAdd X] [MeasurableAdd Y]
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : UniformOn μ B) (g : UniformOn ν C) (mB : MeasurableSet B) (mC : MeasurableSet C) :
    UniformOn (μ.prod ν) (B ×ˢ C) := by
  have eq (a : X × Y) :
      domain (B ×ˢ C) a = domain B a.1 ×ˢ domain C a.2 := by
    ext ⟨x,y⟩
    simp only [domain,mem_ofPred_eq, mem_prod, Prod.fst_add, Prod.snd_add]
    tauto
  apply of_preserves
  intro a
  rw [eq,eq, ←Measure.prod_restrict, ←Measure.prod_restrict]
  exact (h.preserves mB a.1).prod (g.preserves mC a.2)

end

variable {P : Type} [Fintype P] {X : P → Type}
    [∀ i, MeasurableSpace (X i)] [∀ i, AddCommGroup (X i)]
    [∀ i, MeasurableAdd (X i)]
    {μ : ∀ i, Measure (X i)} [∀ i, IsFiniteMeasure (μ i)]
    {B : ∀ i, Set (X i)}

theorem pi (h : ∀ i, UniformOn (μ i) (B i)) (mB : ∀ i, MeasurableSet (B i)) :
    UniformOn (Measure.pi μ) (Set.univ.pi B) := by
  have eq (a : ∀ i, X i) : domain (Set.univ.pi B) a =
      Set.univ.pi (fun i => domain (B i) (a i)) := by
    ext x
    simp only [domain, mem_ofPred_eq, Set.mem_pi, mem_univ, forall_true_left,
      Pi.add_apply, forall_and]
  apply of_preserves
  intro a
  rw [eq,eq,Measure.restrict_pi_pi,Measure.restrict_pi_pi]
  exact measurePreserving_pi _ _ (fun i => (h i).preserves (mB i) (a i))

#print axioms prod
#print axioms pi
end ConcreteF.TriEnergy.Residual.UniformOn
