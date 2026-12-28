import FullProof
open Set Filter MeasureTheory
open scoped Pointwise Classical BigOperators ENNReal
noncomputable section
namespace RationalSections.Localization
namespace JointLaw

/- A pair of subsets is encoded by its two membership bits at each point.
   The sample space need not itself carry an affine group action. -/
variable {k Y : Type*} [MeasurableSpace Y]

def left (u : k → Bool × Bool) : Set k := {i | (u i).1 = true}
def right (u : k → Bool × Bool) : Set k := {i | (u i).2 = true}

theorem left_meas (i : k) : MeasurableSet {u : k → Bool × Bool | i ∈ left u} :=
  (measurableSet_singleton true).preimage (measurable_pi_apply i).fst

theorem right_meas (i : k) : MeasurableSet {u : k → Bool × Bool | i ∈ right u} :=
  (measurableSet_singleton true).preimage (measurable_pi_apply i).snd

variable [Countable k]

theorem hit_meas (V : Finset k) :
    MeasurableSet (rayHits left right V) := by
  unfold rayHits
  rw [Set.ofPred_and]
  apply MeasurableSet.inter
  · rw [Set.ofPred_exists]
    refine MeasurableSet.iUnion fun i => ?_
    rw [Set.ofPred_and]
    exact (MeasurableSet.const _).inter (left_meas i)
  · rw [Set.ofPred_exists]
    refine MeasurableSet.iUnion fun i => ?_
    rw [Set.ofPred_and]
    exact (MeasurableSet.const _).inter (right_meas i)

theorem both_meas :
    MeasurableSet {u : k → Bool × Bool | (left u).Nonempty ∧ (right u).Nonempty} := by
  change MeasurableSet {u : k → Bool × Bool | (∃ i, i ∈ left u) ∧ (∃ i, i ∈ right u)}
  rw [Set.ofPred_and,Set.ofPred_exists,Set.ofPred_exists]
  exact (MeasurableSet.iUnion left_meas).inter (MeasurableSet.iUnion right_meas)

variable [Field k] [CharZero k]

/-- Lemma A.2 with invariance of the joint law, on any measure space, including
    infinite measures. Each of the two subsets is given by its membership bits. -/
theorem directions_of_invariant_law (μ : Measure Y) (X : Y → k → Bool × Bool)
    (mx : Measurable X) (C : ℝ≥0∞) (fin : C ≠ ∞)
    (inv : ∀ i j : k, i ≠ j → (μ.map X).map (fun u t => u (i+(j-i)*t)) = μ.map X)
    (b : ∀ V : Finset k, μ (rayHits (left ∘ X) (right ∘ X) V) ≤ C * V.card)
    (dis : ∀ᵐ x ∂μ, Disjoint (left (X x)) (right (X x)))
    (pos : 0 < μ {x | (left (X x)).Nonempty ∧ (right (X x)).Nonempty}) :
    0 < μ {x | 0 ∈ left (X x) ∧ 1 ∈ right (X x) ∧
      (AllAffineCopies (inverseDirections (right (X x))) ∨
       AllAffineCopies (shiftedDirections (left (X x))))} := by
  have H : DirectionLaw (μ.map X) left right C := by
    refine ⟨fin,left_meas,right_meas,?_,?_⟩
    · intro V
      rw [Measure.map_apply mx (hit_meas V)]
      exact b V
    · intro i j e
      refine ⟨fun u t => u (i+(j-i)*t),⟨?_,inv i j e⟩,?_⟩
      · exact measurable_pi_lambda _ fun t => measurable_pi_apply _
      · exact Eventually.of_forall fun _ _ => ⟨Iff.rfl,Iff.rfl⟩
  have d : ∀ᵐ u ∂μ.map X, Disjoint (left u) (right u) := by
    have avoid : ∀ᵐ u ∂μ.map X, ∀ i : k, ¬ (i ∈ left u ∧ i ∈ right u) := by
      refine ae_all_iff.mpr fun i => ?_
      rw [ae_iff]
      simp only [not_not]
      rw [Set.ofPred_and,Measure.map_apply mx ((left_meas i).inter (right_meas i))]
      apply nonpos_iff_eq_zero.mp
      refine (measure_mono_ae ?_).trans (measure_empty.le)
      filter_upwards [dis] with x h
      exact fun q => (Set.disjoint_left.mp h q.1 q.2).elim
    filter_upwards [avoid] with u h
    exact Set.disjoint_left.mpr fun i a b => h i ⟨a,b⟩
  have pos' : 0 < μ.map X {u | (left u).Nonempty ∧ (right u).Nonempty} := by
    rw [Measure.map_apply mx both_meas]
    exact pos
  have good := H.joint (difference_density grid_szemeredi k) d pos'
  rw [Measure.map_apply mx H.good_measurable] at good
  exact good

#print axioms directions_of_invariant_law
end JointLaw
end RationalSections.Localization
