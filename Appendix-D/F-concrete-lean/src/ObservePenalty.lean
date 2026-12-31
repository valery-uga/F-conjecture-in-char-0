import ObserveSubset

/-! Elementary symmetric sums of commuting positive contractions. -/
open scoped Classical
open Finset ConcreteF.Final ConcreteF.TriEnergy ConcreteF.TriEnergy.Spectral
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 700000
variable {k G I : Type*} [Field k] [CommGroup G] {T : Table k} {D : G →* Posn k}
variable {P : I → Op G} {f : T.Point → ℝ}

theorem three_bound (g : ∀ i, Spectral.Good T D (P i))
    (c : ∀ i, Spectral.Good T D (1-P i)) (S : Finset I) (hf : FiniteVec T f) :
    ∑ i ∈ S, form T D (P i) f ≤ 2*sqNorm T f +
      ∑ J ∈ S.powersetCard 3, form T D (∏ i ∈ J, P i) f := by
  have h := (penalties g c S).2.psd f hf
  rw [form_sub T D _ _ hf,form_add T D _ _ hf,form_add T D _ _ hf,form_one,elem,
    form_sum T D _ _ hf,form_sum T D _ _ hf] at h
  linarith only [h]

theorem count_bound (g : ∀ i, Spectral.Good T D (P i))
    (c : ∀ i, Spectral.Good T D (1-P i)) (S : Finset I) (hf : FiniteVec T f)
    {b : ℝ} (hb : 0 ≤ b)
    (bound : ∀ J ∈ S.powersetCard 3, form T D (∏ i ∈ J, P i) f ≤ b) :
    ∑ i ∈ S, form T D (P i) f ≤ 2*sqNorm T f + (S.card:ℝ)^3*b := by
  refine (three_bound g c S hf).trans (add_le_add le_rfl ((sum_le_sum bound).trans ?_))
  rw [sum_const,nsmul_eq_mul,card_powersetCard]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow S.card 3) hb

#print axioms count_bound
end ConcreteF.Windows.Observe
