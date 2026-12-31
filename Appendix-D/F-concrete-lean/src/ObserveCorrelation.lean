import ObserveDirection

/-! The empirical second moment in Note P, allowing arbitrary finite laws. -/
open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 650000
variable {k : Type*} [Field k] {T : Table k} {I A : Type*} [Fintype I] [Fintype A]
variable {f Y : I → T.Point → ℝ} {e : ℝ} {r : I → ℝ}

theorem correlation (he : 0 ≤ e) (err : ∑ i, r i ^ 2 ≤ e^2)
    (norm : ∑ i, sqNorm T (f i) ≤ 1) (a b : I → Posn k)
    (per : ∀ i, pair T (f i) (shift T ((a i)⁻¹ * b i) (f i)) ≤
      sqNorm T (Y i) + 2*e*sqNorm T (f i) + 14*(rootNorm T (f i) * r i)) :
    familyPair T (fun _ => 1) (fun i => shift T (a i) (f i)) (fun i => shift T (b i) (f i)) ≤
      familySq T (fun _ => 1) Y + 16*e := by
  have bound := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => per i)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at bound
  have cs : ∑ i, rootNorm T (f i) * r i ≤ e := by
    refine (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => rootNorm T (f i)) r).trans ?_
    simp only [rootNorm_sq]
    exact (mul_le_mul ((Real.sqrt_le_sqrt norm).trans_eq Real.sqrt_one)
      ((Real.sqrt_le_sqrt err).trans_eq (Real.sqrt_sq he)) (Real.sqrt_nonneg _) zero_le_one).trans_eq (one_mul _)
  simp only [familyPair,familySq,wgt,one_mul,pair_shift_left,←shift_mul]
  refine bound.trans ?_
  linarith only [cs,mul_le_mul_of_nonneg_left norm he]

#print axioms correlation
end ConcreteF.Windows.Observe
