import SignedCutScalar

/-!
# Integrating the cut inequality independently of the number of places

First bound each cut, using the comparison on cuts with two small
drifts. For the other cuts estimate the relevant mass by the reciprocal
square of the positive level. Averaging the squared drifts accounts
for those cuts without a factor depending on the number of places.
-/

open scoped Classical BigOperators
open ConcreteF.Final
noncomputable section
namespace ConcreteF.TriEnergy

variable {S I : Type*} [Fintype S] [Fintype I]

def cutValues (a : S → I → ℝ) (i : I) := fun j => a j i
def coveredCut (a : S → I → ℝ) (r : ℝ) (A : Cut S) (i : I) :=
  splitGood (cutValues a i) r A

namespace Signed

variable {w : I → ℝ} {P E : I → Prop} {σ τ u ε β δ : ℝ}

theorem mass_energy (hw : ∀ i, 0 ≤ w i) (f : I → ℝ)
    (level : ∀ i, P i → σ^2 ≤ f i ^ 2) :
    mass w P * σ^2 ≤ wgt w (fun i => f i ^ 2) := by
  change wgt w (fun i => flag (P i)) * σ^2 ≤ _
  rw [← wgt_mul]
  refine wgt_mono hw fun i => ?_
  by_cases hi : P i
  · rw [flag_true hi,one_mul]
    exact level i hi
  rw [flag_false hi,zero_mul]
  exact sq_nonneg _

theorem level_mass (hw : ∀ i, 0 ≤ w i) (f : I → ℝ)
    (hf : wgt w (fun i => f i ^ 2) ≤ 1) (ht : 0 < τ) (level : ∀ i, P i → τ ≤ f i) :
    mass w P ≤ 1 / τ^2 := by
  rw [le_div_iff₀ (by positivity : 0 < τ^2)]
  exact (mass_energy hw f (fun i hi => pow_le_pow_left₀ ht.le (level i hi) 2)).trans hf

theorem cut_cost (hw : ∀ i, 0 ≤ w i) (a : S → I → ℝ)
    (hP : mass w P ≤ 1/τ^2) (hPE : ∀ i, P i → E i)
    (ht : 0 < τ) (hu : 0 < u) (hδ : 0 ≤ δ)
    (d : Cut S → ℝ)
    (conflict : ∀ A, d A ≤ u → d (complementCut A) ≤ u →
      mass w (fun i => E i ∧ coveredCut a σ A i) ≤ δ/10^6)
    (A : Cut S) :
    mass w (fun i => P i ∧ coveredCut a σ A i) ≤
      δ/10^6 + ((d A)^2 + (d (complementCut A))^2) / (u^2*τ^2) := by
  by_cases good : d A ≤ u ∧ d (complementCut A) ≤ u
  · apply le_trans _ (le_add_of_nonneg_right (by positivity))
    refine le_trans ?_ (conflict A good.1 good.2)
    exact mass_mono hw (fun i hi => ⟨hPE i hi.1, hi.2⟩)
  have hdu : u^2 ≤ (d A)^2 + (d (complementCut A))^2 := by
    by_cases ha : d A ≤ u
    · have hb : u ≤ d (complementCut A) := le_of_not_ge fun h => good ⟨ha,h⟩
      exact le_add_of_nonneg_of_le (sq_nonneg _) (pow_le_pow_left₀ hu.le hb 2)
    exact le_add_of_le_of_nonneg (pow_le_pow_left₀ hu.le (le_of_not_ge ha) 2) (sq_nonneg _)
  refine le_trans (mass_mono hw (Q := P) (fun _ h => h.1)) (hP.trans ?_)
  apply le_add_of_nonneg_of_le (by positivity)
  field_simp
  exact hdu

theorem mean_cost (hw : ∀ i, 0 ≤ w i) (a : S → I → ℝ)
    (hP : mass w P ≤ 1/τ^2) (hPE : ∀ i, P i → E i)
    (ht : 0 < τ) (hu : 0 < u) (hδ : 0 ≤ δ)
    (d : Cut S → ℝ) (hd : (𝔼 A, d A ^ 2) ≤ (15 * ε)^2)
    (conflict : ∀ A, d A ≤ u → d (complementCut A) ≤ u →
      mass w (fun i => E i ∧ coveredCut a σ A i) ≤ δ/10^6) :
    (𝔼 A, mass w (fun i => P i ∧ coveredCut a σ A i)) ≤
      δ/10^6 + 450 * ε^2 / (u^2 * τ^2) := by
  apply le_trans (expect_mono (cut_cost hw a hP hPE ht hu hδ d conflict))
  have rev : (𝔼 A, d (complementCut A)^2) = 𝔼 A, d A ^ 2 :=
    Fintype.expect_equiv (opposite S) _ _ fun _ => rfl
  rw [Finset.expect_add_distrib, Fintype.expect_const, ← Finset.expect_div,
    Finset.expect_add_distrib, rev]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (by linarith only [hd]) (by positivity))

theorem mean_lower (hw : ∀ i, 0 ≤ w i) (a : S → I → ℝ) (hb : 0 < β)
    (htot : ∀ i, P i → β/2 ≤ ∑ j, a j i)
    (small : ∀ i, P i → ∀ j, |a j i| < β/32) :
    mass w P * (1/6720) ≤ 𝔼 A, mass w (fun i => P i ∧ coveredCut a (β/32) A i) := by
  let R i A := P i ∧ coveredCut a (β/32) A i
  change wgt w (fun i => flag (P i)) * (1/6720) ≤ 𝔼 A, mass w (fun i => R i A)
  rw [← wgt_mul, ← mass_expect w R]
  refine wgt_mono hw fun i => ?_
  by_cases hi : P i
  · rw [flag_true hi,one_mul]
    let s := ∑ j, a j i
    have ts : β/2 ≤ s := htot i hi
    have ps : 0 < s := by linarith
    have bound : ∀ j, |cutValues a i j| < s/8 :=
      fun j => (small i hi j).trans_le (by linarith)
    apply le_trans (signed_cut (cutValues a i) rfl ps bound)
    have le : β/32 ≤ s/16 := by linarith
    exact prob_mono (fun A hA => ⟨hi, le.trans hA.1, le.trans hA.2⟩)
  rw [flag_false hi,zero_mul]
  exact prob_nn _

/-- Error after discarding the clipped and small-total exceptions. -/
theorem residual (hw : ∀ i, 0 ≤ w i) (a : S → I → ℝ)
    (hP : mass w P ≤ 1/τ^2) (hPE : ∀ i, P i → E i)
    (ht : 0 < τ) (hu : 0 < u) (hδ : 0 ≤ δ)
    (d : Cut S → ℝ) (hd : (𝔼 A, d A ^ 2) ≤ (15 * ε)^2)
    (conflict : ∀ A, d A ≤ u → d (complementCut A) ≤ u →
      mass w (fun i => E i ∧ coveredCut a (β/32) A i) ≤ δ/10^6)
    (hb : 0 < β) (htot : ∀ i, P i → β/2 ≤ ∑ j, a j i)
    (small : ∀ i, P i → ∀ j, |a j i| < β/32) :
    mass w P ≤ 6720 * (δ/10^6 + 450*ε^2/(u^2*τ^2)) := by
  have main := (mean_lower hw a hb htot small).trans (mean_cost hw a hP hPE ht hu hδ d hd conflict)
  linarith only [main]

#print axioms mean_lower
#print axioms mean_cost
#print axioms residual
end Signed
end ConcreteF.TriEnergy
