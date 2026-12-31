import CRTLatticeArch

/-!
# Two-sided operator bounds for the archimedean change of coordinates
-/
open scoped Classical NumberField
open NumberField ExplicitCurve
noncomputable section
namespace ConcreteF.CRT.Lattice
set_option exponentiation.threshold 2048
set_option maxRecDepth 3900
set_option maxHeartbeats 1200000
attribute [local irreducible] ConcreteF.dimD ConcreteF.primeP

def inverseCost : ℕ := 3*primeP * (dimD * columnMax)

theorem value_bound (u : Arch) {r : ℝ} (h : ∀ i, |u i| ≤ r)
    (v : InfinitePlace Ground) :
    ‖archEquiv u v‖ ≤ (dimD:ℝ)*r := by
  rw [archEquiv_apply, archMap_apply]
  refine (norm_sum_le _ _).trans ?_
  have h' (i : Fin dimD) : ‖(u i:ℂ)*phases v^i.val‖ ≤ r := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_pow,phases_norm,one_pow,mul_one]
    exact h i
  refine (Finset.sum_le_sum fun i _ => h' i).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem forward_bound (u : Arch) : ‖archEquiv u‖ ≤ (dimD:ℝ)*‖u‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ (dimD:ℝ)*‖u‖)).mpr
  exact value_bound u (fun i => (Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm u i))

private theorem one_term (z : ComplexArch) {r : ℝ} (h : ∀ v, ‖z v‖ ≤ r)
    (v : InfinitePlace Ground) (j : ℕ) :
    |fourierTerm (3*primeP) (phases v) (z v) j| ≤ 2*r := by
  have hn : 1 ≤ 3*primeP := Nat.mul_pos (by decide) primeP_prime.pos
  have small : |(z v / phases v^j).re| ≤ r :=
    (Complex.abs_re_le_norm _).trans (by simpa [norm_div,norm_pow,phases_norm] using h v)
  rw [fourierTerm,abs_div,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
    abs_of_nonneg (by positivity : 0 ≤ ((3*primeP:ℕ):ℝ))]
  refine (div_le_self (by positivity) (by exact_mod_cast hn : (1:ℝ) ≤ ((3*primeP:ℕ):ℝ))).trans ?_
  exact mul_le_mul_of_nonneg_left small (by norm_num)

theorem fourier_bound (z : ComplexArch) {r : ℝ} (h : ∀ v, ‖z v‖ ≤ r)
    (j : ℕ) : |fourierCoeffs (3*primeP) phases z j| ≤ (dimD:ℝ)*r := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (fun v _ => one_term z h v j)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← count_complex, Nat.cast_mul,
    Nat.cast_ofNat]
  ring

theorem inverse_value_bound (z : ComplexArch) {r : ℝ} (h : ∀ v, ‖z v‖ ≤ r)
    (i : Fin dimD) : |archEquiv.symm z i| ≤ (inverseCost:ℝ)*r := by
  rw [archEquiv_symm,interpolate]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have step (j : ℕ) (hj : j ∈ Finset.range (3*primeP)) :
      |fourierCoeffs (3*primeP) phases z j * (powerColumn j i:ℝ)| ≤
        ((dimD:ℝ)*r) * columnMax := by
    rw [abs_mul]
    have f := fourier_bound _ h j
    exact mul_le_mul f (column_bound i hj) (abs_nonneg _) ((abs_nonneg _).trans f)
  refine (Finset.sum_le_sum step).trans_eq ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,inverseCost]
  push_cast
  ring

theorem inverse_bound (z : ComplexArch) : ‖archEquiv.symm z‖ ≤ (inverseCost:ℝ) * ‖z‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ (inverseCost:ℝ) * ‖z‖)).mpr
  intro i
  rw [Real.norm_eq_abs]
  exact inverse_value_bound _ (norm_le_pi_norm z) i

theorem inverseCost_le {t : ℕ} (ht : primeP ≤ t) : inverseCost ≤ E t := by
  have b : 100 ≤ t := (show 100 ≤ 2^816 by decide +kernel).trans (primeP_large.le.trans ht)
  have lo : 2 ≤ t := (by decide : 2 ≤ 100).trans b
  have n := (Within.start lo ((by decide : 3 ≤ 100).trans b)).mul (Within.start lo ht)
  have d := dimWithin ht
  have cost := n.mul (d.mul ((d.mul d).pow (n.weaken boundExponent_eq.le)))
  exact cost.pay (Nat.le_trans (by decide) b)

#print axioms forward_bound
#print axioms inverse_bound
#print axioms inverseCost_le
end ConcreteF.CRT.Lattice
