import ResidualDiscCompare
import ResidualBall
import ResidualProductUniform

/-!
# Covariance and small atoms for a product of real-place discs and finite-place balls

All finite-place coordinates retain their entire support, by the
ultrametric inequality. The comparison loss comes only from the annuli.
-/
open MeasureTheory Set Metric
open ConcreteF.Final ConcreteF.TriEnergy.Tree
open scoped Classical
noncomputable section
namespace ConcreteF.TriEnergy.Residual

private theorem rectangle_loss {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {A : Set X} {B : Set Y} (mA : MeasurableSet A) (mB : MeasurableSet B)
    {t : ℝ} (loss : μ.real Aᶜ ≤ t) (support : ∀ᵐ y ∂ν, y ∈ B) :
    (μ.prod ν).real (A ×ˢ B)ᶜ ≤ t := by
  have p : MeasurePreserving Prod.fst (μ.prod ν) μ := measurePreserving_fst
  have q : MeasurePreserving Prod.snd (μ.prod ν) ν := measurePreserving_snd
  have sub : (A ×ˢ B)ᶜ ⊆ Prod.fst ⁻¹' Aᶜ ∪ Prod.snd ⁻¹' Bᶜ := by
    intro x bad
    by_cases ha : x.1 ∈ A
    · exact Or.inr (fun hb => bad ⟨ha,hb⟩)
    exact Or.inl ha
  refine (measureReal_mono sub).trans ((measureReal_union_le _ _).trans ?_)
  have e : ν Bᶜ = 0 := ae_iff.mp support
  rw [Measure.real_def,p.measure_preimage mA.compl.nullMeasurableSet,
      Measure.real_def,q.measure_preimage mB.compl.nullMeasurableSet,e,
      ENNReal.toReal_zero,add_zero]
  exact loss

private theorem ultra_cell {K : Type} [NormedField K] [IsUltrametricDist K]
    {x y z d : K} {S : ℝ} (hx : x ∈ closedBall d S) (hxz : ‖x-z‖ ≤ S)
    (hyz : ‖y-z‖ ≤ S) : y ∈ closedBall d S := by
  rw [mem_closedBall,dist_eq_norm] at hx ⊢
  rw [← sub_add_sub_cancel y z d]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hyz ?_)
  rw [← sub_add_sub_cancel z x d]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ hx)
  rwa [norm_sub_rev]

private theorem ultra_cells {K X k : Type} [NormedField K] [IsUltrametricDist K]
    {j : k → K} {r s : X → k} (P : X → K) {d : K} {S : ℝ}
    (fr : ∀ x, ‖P x - j (r x)‖ ≤ S)
    (fs : ∀ x, ‖P x - j (s x)‖ ≤ S)
    (x : X) (hx : P x ∈ closedBall d S) (y : X)
    (hit : r y = r x ∨ s y = r x ∨ r y = s x ∨ s y = s x) :
    P y ∈ closedBall d S := by
  rcases hit with h | h | h | h
  · exact ultra_cell hx (fr x) (by rw [← h]; exact fr y)
  · exact ultra_cell hx (fr x) (by rw [← h]; exact fs y)
  · exact ultra_cell hx (fs x) (by rw [← h]; exact fr y)
  · exact ultra_cell hx (fs x) (by rw [← h]; exact fs y)

theorem discLaw_small_at (c u : ℂ) {r δ : ℝ} (hr : 0 < r)
    (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    (discLaw c r).real (closedBall u (δ*r)) ≤ δ := by
  have m : MeasurePreserving (fun z : ℂ => z-u) (discLaw c r) (discLaw (c-u) r) := by
    refine ⟨measurable_id.sub measurable_const,?_⟩
    simpa only [one_mul,norm_one,sub_eq_add_neg] using
      discLaw_map c (-u) (a := (1:ℂ)) one_ne_zero hr
  have e : closedBall u (δ*r) = (fun z : ℂ => z-u) ⁻¹' closedBall 0 (δ*r) := by
    ext z
    simp [mem_closedBall,dist_eq_norm]
  rw [e,Measure.real_def,m.measure_preimage measurableSet_closedBall.nullMeasurableSet]
  have eq : closedBall (0:ℂ) (δ*r) = {z : ℂ | ‖z‖ ≤ δ*r} := by
    ext z
    simp [mem_closedBall]
  rw [eq]
  exact discLaw_small _ hr h0 h1

variable {A P : Type} [Fintype A] [Fintype P] {K : P → Type}
    [∀ i, NormedField (K i)] [∀ i, ProperSpace (K i)] [∀ i, MeasurableSpace (K i)]
    [∀ i, BorelSpace (K i)]
    (c : A → ℂ) (R : A → ℝ) (d : ∀ i, K i) (S : P → ℝ) (hS : ∀ i, 0 < S i)

abbrev boxLaw :=
  (Measure.pi (fun i => discLaw (c i) (R i))).prod
    (Measure.pi (fun i => ballLaw (d i) (S i) (hS i)))

theorem boxLaw_probability (hR : ∀ i, 0 < R i) :
    IsProbabilityMeasure (boxLaw c R d S hS) := by
  have p : ∀ i, IsProbabilityMeasure (discLaw (c i) (R i)) :=
    fun i => discLaw_probability _ (hR i)
  unfold boxLaw
  infer_instance

theorem boxLaw_uniform (hR : ∀ i, 0 < R i) :
    UniformOn (boxLaw c R d S hS)
      (Set.univ.pi (fun i => closedBall (c i) (R i)) ×ˢ
       Set.univ.pi (fun i => closedBall (d i) (S i))) := by
  have p : ∀ i, IsProbabilityMeasure (discLaw (c i) (R i)) :=
    fun i => discLaw_probability _ (hR i)
  exact (UniformOn.pi (fun i => discLaw_uniform (c i) (R i))
    (fun _ => measurableSet_closedBall)).prod
    (UniformOn.pi (fun i => ballLaw_uniform (d i) (hS i))
      (fun _ => measurableSet_closedBall))
    (MeasurableSet.univ_pi fun _ => measurableSet_closedBall)
    (MeasurableSet.univ_pi fun _ => measurableSet_closedBall)

theorem boxLaw_loss (hR : ∀ i, 0 < R i) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1/2) :
    (boxLaw c R d S hS).real
      (Set.univ.pi (fun i => closedBall (c i) ((1-2*δ)*R i)) ×ˢ
       Set.univ.pi (fun i => closedBall (d i) (S i)))ᶜ ≤ Fintype.card A * (4*δ) := by
  have p : ∀ i, IsProbabilityMeasure (discLaw (c i) (R i)) :=
    fun i => discLaw_probability _ (hR i)
  apply rectangle_loss (MeasurableSet.univ_pi fun _ => measurableSet_closedBall)
    (MeasurableSet.univ_pi fun _ => measurableSet_closedBall)
  · have e (G : A → Set ℂ) : Set.univ.pi G = {x | ∀ i, x i ∈ G i} := by
      ext
      simp
    rw [e]
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
      pi_exception (G := fun i => closedBall (c i) ((1-2*δ)*R i))
        (fun _ => measurableSet_closedBall) (fun i => disc_cells_loss (c i) (hR i) h0 h1)
  · filter_upwards [pi_ae_coordinates (fun i => ballLaw_supported (d i) (hS i))] with x hx
    exact fun i _ => hx i

variable {k : Type} [AddCommGroup k] {Λ : AddSubgroup k}
    {j : k →+ (A → ℂ) × (∀ i, K i)} {r s : (A → ℂ) × (∀ i, K i) → k}
    {p q : Law k} {δ : ℝ}

theorem boxLaw_atom (hR : ∀ i, 0 < R i) (h0 : 0 ≤ δ) (h1 : δ ≤ 1)
    (a : Cells Λ j r) (rp : Atomic (boxLaw c R d S hS) r p) (i : A)
    (fr : ∀ x, ‖x.1 i - (j (r x)).1 i‖ ≤ δ*R i) (l : k) :
    p.eval (fun x => flag (x = l)) ≤ δ := by
  have u : ∀ i, IsProbabilityMeasure (discLaw (c i) (R i)) :=
    fun i => discLaw_probability _ (hR i)
  have m : MeasurePreserving Prod.fst (boxLaw c R d S hS)
      (Measure.pi (fun i => discLaw (c i) (R i))) := measurePreserving_fst
  have n := (measurePreserving_eval (fun i => discLaw (c i) (R i)) i).comp m
  have sub : {x | r x = l} ⊆ (Function.eval i ∘ Prod.fst) ⁻¹' closedBall ((j l).1 i) (δ*R i) := by
    intro x hx
    change r x = l at hx
    change x.1 i ∈ closedBall ((j l).1 i) (δ*R i)
    rw [mem_closedBall,dist_eq_norm,← hx]
    exact fr x
  rw [rp.content a.fibers]
  refine (measureReal_mono sub).trans ?_
  rw [Measure.real_def,n.measure_preimage measurableSet_closedBall.nullMeasurableSet]
  exact discLaw_small_at _ _ (hR i) h0 h1

theorem boxLaw_compare [Countable k] [∀ i, IsUltrametricDist (K i)]
    (hR : ∀ i, 0 < R i) (h0 : 0 ≤ δ) (h1 : δ ≤ 1/2)
    (a : Cells Λ j r) (b : Cells Λ j s)
    (rp : Atomic (boxLaw c R d S hS) r p) (sq : Atomic (boxLaw c R d S hS) s q)
    (fr : ∀ x i, ‖x.1 i - (j (r x)).1 i‖ ≤ δ*R i)
    (fs : ∀ x i, ‖x.1 i - (j (s x)).1 i‖ ≤ δ*R i)
    (gr : ∀ x i, ‖x.2 i - (j (r x)).2 i‖ ≤ S i)
    (gs : ∀ x i, ‖x.2 i - (j (s x)).2 i‖ ≤ S i) :
    Close (8*Fintype.card A*δ) p q := by
  have pr := boxLaw_probability c R d S hS hR
  rw [show (8:ℝ)*Fintype.card A*δ = 2*(Fintype.card A*(4*δ)) by ring]
  apply a.compare b (boxLaw_uniform c R d S hS hR) rp sq _
    (boxLaw_loss c R d S hS hR h0 h1)
  intro x hx y hit
  constructor
  · intro i _
    exact disc_cells_inside (j := fun z => (j z).1 i) (c i) (fun x => x.1 i)
      (fun x => fr x i) (fun x => fs x i) x (hx.1 i trivial) y hit
  intro i _
  exact ultra_cells (j := fun z => (j z).2 i) (fun x => x.2 i)
    (fun x => gr x i) (fun x => gs x i) x (hx.2 i trivial) y hit

#print axioms boxLaw_compare
#print axioms boxLaw_atom
end ConcreteF.TriEnergy.Residual
