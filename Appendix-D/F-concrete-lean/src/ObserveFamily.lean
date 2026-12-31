import ObserveDeviation

/-! The empirical second moment in Note P, allowing arbitrary finite laws. -/
open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 650000
variable {k : Type*} [Field k] {T : Table k} {I A : Type*} [Fintype I] [Fintype A]
variable {f Y : I → T.Point → ℝ} {e : ℝ} {r : I → ℝ}

theorem fam_close (he : 0 ≤ e) (err : ∑ i, r i ^ 2 ≤ e^2)
    (per : ∀ i, rootNorm T (f i - Y i) ≤ r i) :
    familyNorm T (fun _ => 1) (f-Y) ≤ e := by
  unfold familyNorm
  refine (Real.sqrt_le_sqrt (le_trans ?_ err)).trans_eq (Real.sqrt_sq he)
  simp only [familySq,wgt,one_mul,Pi.sub_apply]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [←rootNorm_sq]
  exact pow_le_pow_left₀ (rootNorm_nn _ _) (per i) 2

theorem fam_cross {C : I → Type*} [∀ i, Fintype (C i)] (q : ∀ i, C i → ℝ)
    (hq : ∀ i, IsLaw (q i)) (s : ∀ i, C i → Posn k) (hf : ∀ i, FiniteVec T (f i))
    (norm : ∑ i, sqNorm T (f i) ≤ 1)
    (he : 0 ≤ e) (err : ∑ i, r i ^ 2 ≤ e^2)
    (hy : ∀ i, Y i = avgShift T (q i) (s i) (f i))
    (ds : ∀ i a, rootNorm T (shift T (s i a) (Y i) - Y i) ≤ 2*r i)
    (g : I → Posn k) (dg : ∀ i, rootNorm T (shift T (g i) (Y i) - Y i) ≤ 2*r i) :
    familySq T (fun _ => 1) Y - 4*e ≤
      familyPair T (fun _ => 1) (fun i => shift T (g i) (f i)) Y := by
  have cs : ∑ i, rootNorm T (f i) * r i ≤ e := by
    refine (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => rootNorm T (f i)) r).trans ?_
    simp only [rootNorm_sq]
    exact (mul_le_mul ((Real.sqrt_le_sqrt norm).trans_eq Real.sqrt_one)
      ((Real.sqrt_le_sqrt err).trans_eq (Real.sqrt_sq he)) (Real.sqrt_nonneg _) zero_le_one).trans_eq (one_mul _)
  simp only [familyPair,familySq,wgt,one_mul]
  have l := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    cross_lower (hq i) (s i) (hf i) (hy i) (ds i) (g i) (dg i))
  rw [Finset.sum_sub_distrib,←Finset.mul_sum] at l
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_left cs (by norm_num : (0:ℝ) ≤ 4)) _).trans l

#print axioms fam_cross
end ConcreteF.Windows.Observe
