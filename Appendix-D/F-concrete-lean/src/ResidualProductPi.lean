import ResidualProductTV

/-! # Telescoping error on products over finite sets of places -/
open MeasureTheory Set Filter
open scoped Classical ENNReal
noncomputable section
namespace ConcreteF.TriEnergy.Residual.TV

variable {I : Type*} [Fintype I] {X : I → Type*} [∀ i, MeasurableSpace (X i)]

/-- Evaluation on a dependent product with a single coordinate. -/
private def evalOne (i : I) : ((j : {k // k = i}) → X j.val) ≃ᵐ X i where
  toFun := fun x => x ⟨i,rfl⟩
  invFun := fun x j => j.property.symm ▸ x
  left_inv := by
    intro x
    funext j
    obtain ⟨_,rfl⟩ := j
    rfl
  right_inv := by intro; rfl
  measurable_toFun := measurable_pi_apply _
  measurable_invFun := by
    refine measurable_pi_lambda _ ?_
    rintro ⟨_,rfl⟩
    exact measurable_id

/-- The laws need agree outside just one coordinate. -/
theorem pi_one {μ ν : ∀ i, Measure (X i)}
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] {ε : ℝ} (i : I)
    (h : TV ε (μ i) (ν i)) (eq : ∀ j, j ≠ i → μ j = ν j) :
    TV ε (Measure.pi μ) (Measure.pi ν) := by
  apply left_equiv _ (measurePreserving_piEquivPiSubtypeProd μ (fun j => j = i))
    (measurePreserving_piEquivPiSubtypeProd ν (fun j => j = i))
  have same : (fun j : {k // ¬k = i} => ν j.val) = (fun j : {k // ¬k = i} => μ j.val) :=
    funext fun j => (eq _ j.property).symm
  let _ : Fintype {j // j = i} := Subtype.fintype (fun j => j = i)
  have lm : MeasurePreserving (evalOne (X := X) i)
      (Measure.pi (fun j : {k // k = i} => μ j.val)) (μ i) :=
    measurePreserving_eval (fun j : {k // k = i} => μ j.val) ⟨i,rfl⟩
  have ln' : MeasurePreserving (evalOne (X := X) i)
      (Measure.pi (fun j : {k // k = i} => ν j.val)) (ν i) :=
    measurePreserving_eval (fun j : {k // k = i} => ν j.val) ⟨i,rfl⟩
  rw [same]
  exact (left_equiv _ lm ln' h).prod_left (Measure.pi (fun j : {k // ¬k = i} => μ j.val))

theorem pi {μ ν : ∀ i, Measure (X i)}
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    {e : I → ℝ} (h : ∀ i, TV (e i) (μ i) (ν i)) :
    TV (∑ i, e i) (Measure.pi μ) (Measure.pi ν) := by
  let L (s : Finset I) (i : I) := if i ∈ s then ν i else μ i
  have mass (s : Finset I) (i : I) : IsProbabilityMeasure (L s i) := by
    dsimp only [L]
    split <;> infer_instance
  have aux (s : Finset I) : TV (∑ i ∈ s, e i) (Measure.pi μ) (Measure.pi (L s)) := by
    induction s using Finset.induction with
    | empty => simpa [L] using refl (Measure.pi μ)
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha,add_comm]
      apply ih.trans
      apply pi_one a
      · simpa only [L,if_pos (Finset.mem_insert_self _ _),if_neg ha] using h a
      · intro j neq
        simp [L,neq]
  simpa [L] using aux Finset.univ

#print axioms pi
end ConcreteF.TriEnergy.Residual.TV
