import VecBasicProfile

/-!
# Movement of quadratic density weights

The variation estimate is applied with respect to the square of the
supporting function, not a probability measure on the whole position group.
-/
open scoped Classical BigOperators
open ConcreteF.Final
noncomputable section
namespace ConcreteF.TriEnergy

variable {k : Type*} [Field k] (T : Table k)

theorem rootNorm_le_familyNorm {I : Type*} [Fintype I]
    (f : I → T.Point → ℝ) (i : I) :
    rootNorm T (f i) ≤ familyNorm T (fun _ => 1) f := by
  apply Real.sqrt_le_sqrt
  simp only [familySq,wgt,one_mul]
  exact Finset.single_le_sum (f := fun j => sqNorm T (f j)) (fun _ _ => sqNorm_nn _ _)
    (Finset.mem_univ i)

theorem pair_of_rows (P : Finset (Posn k)) {f : T.Point → ℝ}
    (hf : ∀ i, i.1 ∉ P → f i = 0) (g : T.Point → ℝ) :
    pair T f g = wgt (T.W P) (fun j => f (row T P j) * g (row T P j)) := by
  let s := Finset.univ.image (row T P)
  have support (i : T.Point) (hi : i ∉ s) : T.vol i * f i * g i = 0 := by
    have hu : i.1 ∉ P := fun hh => hi (Finset.mem_image.mpr
      ⟨(⟨i.1,hh⟩,i.2), Finset.mem_univ _, rfl⟩)
    rw [hf i hu]; simp
  rw [pair, tsum_eq_sum support, Finset.sum_image (row_injective T P).injOn]
  exact Finset.sum_congr rfl (fun _ _ => mul_assoc _ _ _)

theorem pair_weighted_sub {f g : T.Point → ℝ} (hf : FiniteVec T f) (hg : FiniteVec T g)
    (U : T.Point → ℝ) :
    pair T (f-g) ((f+g)*U) = pair T f (f*U) - pair T g (g*U) := by
  unfold pair
  rw [← (hf.pair_summable (f*U)).tsum_sub (hg.pair_summable (g*U))]
  refine tsum_congr fun _ => ?_
  simp only [Pi.sub_apply,Pi.add_apply,Pi.mul_apply]
  ring

theorem tv_drift_pair {f : T.Point → ℝ} {e : ℝ} (hf : FiniteVec T f)
    (bf : rootNorm T f ≤ 1) (g : Posn k) (dg : rootNorm T (shift T g f - f) ≤ e)
    (U : T.Point → ℝ) (hU : ∀ i, |U i| ≤ 1) :
    |pair T f (f * (shift T g U - U))| ≤ 2 * e := by
  let a := shift T g⁻¹ f
  have ha : FiniteVec T a := hf.shift _
  have e₁ : rootNorm T (a-f) ≤ e := (rootNorm_inv_sub T g f).trans_le dg
  have e₂ : rootNorm T ((a+f)*U) ≤ 2 :=
    (rootNorm_mul_bound T (ha.add hf) hU).trans ((rootNorm_add_le T ha hf).trans (by
      rw [show rootNorm T a = rootNorm T f from rootNorm_shift T _ f]
      linarith only [bf]))
  have hh : pair T f (f * shift T g U) = pair T a (a*U) := by
    rw [← pair_shift T g⁻¹, show shift T g⁻¹ (f * shift T g U) =
      shift T g⁻¹ f * shift T g⁻¹ (shift T g U) from rfl, ← shift_mul,
      inv_mul_cancel, shift_one]
  rw [mul_sub,pair_sub_right T f (hf.mul_right _) (hf.mul_right _),hh,
    ← pair_weighted_sub T ha hf U, mul_comm (2:ℝ)]
  exact (pair_le T (ha.sub hf) ((ha.add hf).mul_right U)).trans
    (mul_le_mul e₁ e₂ (rootNorm_nn _ _) ((rootNorm_nn _ _).trans e₁))

theorem tv_drift (P : Finset (Posn k)) {f : T.Point → ℝ} {e : ℝ}
    (hf : ∀ i, i.1 ∉ P → f i = 0) (bf : rootNorm T f ≤ 1)
    (g : Posn k) (dg : rootNorm T (shift T g f - f) ≤ e)
    (U : T.Point → ℝ) (hU : ∀ i, |U i| ≤ 1) :
    |wgt (T.W P) (fun j => f (row T P j)^2 *
      (shift T g U (row T P j) - U (row T P j)))| ≤ 2*e := by
  have h := tv_drift_pair T (finiteVec_of_rows T P _ hf) bf g dg U hU
  rw [pair_of_rows T P hf] at h
  simpa only [Pi.mul_apply, Pi.sub_apply, sq, mul_assoc] using h

#print axioms tv_drift
end ConcreteF.TriEnergy
