import CRTLatticeFull

/-!
# Measurability of the lattice rounding and bounds on its full support

On the full product of the completions every fiber of rounding is a
translate of a measurable cell, or is empty. The target field is countable.
On bounded boxes the error and support bounds hold pointwise.
-/
open scoped Classical NumberField
open NumberField RationalSections ExplicitCurve
open RationalSections.Localization (placeMap completedField local_ultrametric norm_placeMap)
noncomputable section
namespace ConcreteF.CRT.Lattice
set_option exponentiation.threshold 2048
set_option maxRecDepth 3900
set_option maxHeartbeats 1000000
attribute [local irreducible] ConcreteF.dimD ConcreteF.primeP

section
variable (P : Finset Place) [MeasurableSpace (Space P)] [BorelSpace (Space P)]
    {M N : ℕ}

theorem fullCell_measurable (M N : ℕ) : MeasurableSet {z | FullCell P M N z} := by
  unfold FullCell
  rw [Set.ofPred_and,Set.ofPred_forall,Set.ofPred_forall]
  apply MeasurableSet.inter
  · apply MeasurableSet.iInter
    intro i
    have c : Continuous (fun z : Space P => archEquiv.symm z.1 i) :=
      (continuous_apply i).comp (archEquiv.symm.continuous.comp continuous_fst)
    rw [Set.ofPred_and]
    exact (isClosed_le continuous_const c).measurableSet.inter
      (isOpen_lt c continuous_const).measurableSet
  apply MeasurableSet.iInter
  intro v
  have c : Continuous (fun z : Space P => ‖z.2 v‖) :=
    ((continuous_apply v).comp continuous_snd).norm
  exact (isClosed_le c continuous_const).measurableSet

theorem fiber_measurable (hm : 0 < M) (hn : 0 < N) (suit : Suitable P M) (x : Ground) :
    MeasurableSet {z | fullRound P hm hn z = x} := by
  simp only [fullRound_eq hm hn suit, FullLabel]
  by_cases h : IntegralAway P x
  · simp only [h,true_and]
    exact (fullCell_measurable P M N).preimage
      (continuous_id.sub continuous_const).measurable
  simp [h]

theorem fullRound_measurable [MeasurableSpace Ground]
    (hm : 0 < M) (hn : 0 < N) (suit : Suitable P M) :
    Measurable (fullRound P hm hn) := by
  let _ : Countable Ground := OneField.countable
  intro s _
  have eq : fullRound P hm hn ⁻¹' s = ⋃ x : ↥s, {z | fullRound P hm hn z = x.val} := by
    ext z
    rw [Set.mem_preimage,Set.mem_iUnion]
    exact ⟨fun h => ⟨⟨_,h⟩,rfl⟩,fun ⟨⟨x,hx⟩, h⟩ => (show fullRound P hm hn z = x from h).symm ▸ hx⟩
  rw [eq]
  exact MeasurableSet.iUnion (fun x => fiber_measurable P hm hn suit _)

end

variable {P : Finset Place} {M N t : ℕ}

theorem fullRound_arch_error (hm : 0 < M) (hn : 0 < N) (z : Space P)
    (v : InfinitePlace Ground) :
    ‖z.1 v - v.embedding (fullRound P hm hn z) / N‖ ≤ (dimD:ℝ)*((M:ℝ)/N) := by
  let x := fullRound P hm hn z
  let r := archEquiv.symm (z - diagonal P N x).1
  have h (i : Fin dimD) : |r i| ≤ (M:ℝ)/N := by
    have b : 0 ≤ r i ∧ r i < (M:ℝ)/N := (fullRound_spec hm hn z).2.1 i
    rw [abs_of_nonneg b.1]
    exact b.2.le
  have b := value_bound r h v
  unfold r at b
  rw [ContinuousLinearEquiv.apply_symm_apply,Prod.fst_sub,Pi.sub_apply,diagonal_arch] at b
  exact b

theorem fullRound_finite_error (hm : 0 < M) (hn : 0 < N) (z : Space P) (v : ↥P) :
    ‖z.2 v - placeMap (.inr v.val) (fullRound P hm hn z)‖ ≤ valAt v.val M :=
  (fullRound_spec hm hn z).2.2 v

theorem fullRound_short (ht : primeP ≤ t)
    (cap : ∀ v ∈ P, Ideal.absNorm v.asIdeal ≤ t)
    (hm : 0 < M) (hn : 0 < N) (m : M ≤ t) (n : N ≤ t) (z : Space P)
    (arch : ∀ v, ‖z.1 v‖ ≤ (t:ℝ)) (finite : ∀ v, ‖z.2 v‖ ≤ (t:ℝ)) :
    RatFunc.C (fullRound P hm hn z) ∈ opSet omegaK (E (E t)) := by
  obtain ⟨u,hu⟩ := local_choice hm z.2
  have vbound (v : ↥P) : valAt v.val (u v) ≤ (t:ℝ) := by
    let _ := local_ultrametric v.val
    have one : (1:ℝ) ≤ t := by exact_mod_cast primeP_prime.one_lt.le.trans ht
    have close : dist (placeMap (.inr v.val) (u v)) (z.2 v) ≤ (t:ℝ) := by
      rw [dist_comm]
      exact (hu v).trans ((le_nat _ M).trans one)
    have zero : dist (z.2 v) 0 ≤ (t:ℝ) := by simpa using finite v
    have h := (dist_triangle_max _ _ _).trans (max_le close zero)
    rw [dist_zero_right, norm_placeMap] at h
    exact h
  have h := (full_iff z u hu _).mp (fullRound_spec hm hn z)
  exact opSet_mono _ (cellDepth_le_E (ht.trans (E.grows _)))
    (label_short (primeP_prime.one_lt.le.trans (ht.trans (E.grows _)))
      (fun v hv => (cap _ hv).trans (E.grows _)) hn (m.trans (E.grows _))
      (n.trans (E.grows _)) h (convert_bound ht (z.1,u) arch vbound))

#print axioms fullRound_measurable
#print axioms fullRound_short
end ConcreteF.CRT.Lattice
