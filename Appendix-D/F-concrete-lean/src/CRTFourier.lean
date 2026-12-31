import CRT

/-!
# Archimedean interpolation with explicit heights

For the selected embeddings of a cyclotomic field, the images of the
primitive root are different, even up to complex conjugation. Complete them
by their conjugates in the n-point discrete Fourier formula. This gives real
coefficients for arbitrary complex targets. Rounding obtains a finite box
of integers of controlled size and error, without inverting a real matrix.
-/
open scoped Classical NumberField ComplexConjugate
open NumberField
noncomputable section
namespace ConcreteF.CRT

private theorem sum_ratio {n : ℕ} (hn : 0 < n) {u v : ℂ}
    (hu : u^n = 1) (hv : v^n = 1) :
    (∑ j ∈ Finset.range n, (u/v)^j) = if u = v then (n:ℂ) else 0 := by
  have ne : v ≠ 0 := fun h => by rw [h,zero_pow hn.ne'] at hv; exact zero_ne_one hv
  by_cases h : u = v
  · rw [h,div_self ne,if_pos rfl]
    simp
  rw [if_neg h,geom_sum_eq (mt (div_eq_one_iff_eq ne).mp h)]
  simp [div_pow,hu,hv]

/-- Contribution from a single conjugate pair to coefficient j. -/
def fourierTerm (n : ℕ) (a t : ℂ) (j : ℕ) : ℝ := 2 * (t / a^j).re / n

private theorem fourierTerm_cast (n : ℕ) (u a t : ℂ) (j : ℕ) :
    (fourierTerm n a t j : ℂ) * u^j =
      (t / n) * (u/a)^j + (conj t / n) * (u / conj a)^j := by
  rw [fourierTerm,Complex.ofReal_div,← Complex.add_conj, Complex.ofReal_natCast,
    map_div₀,map_pow,div_pow,div_pow]
  ring

theorem fourierTerm_value {n : ℕ} (hn : 0 < n) {u a : ℂ}
    (hu : u^n = 1) (ha : a^n = 1) (sep : u ≠ conj a) (t : ℂ) :
    (∑ j ∈ Finset.range n, (fourierTerm n a t j : ℂ) * u^j) =
    if u = a then t else 0 := by
  have conjA : (conj a)^n = 1 := by rw [←map_pow, ha, map_one]
  simp only [fourierTerm_cast,Finset.sum_add_distrib,← Finset.mul_sum,
    sum_ratio hn hu ha,sum_ratio hn hu conjA,if_neg sep,mul_zero,add_zero]
  split
  · exact div_mul_cancel₀ t (Nat.cast_ne_zero.mpr hn.ne')
  · exact mul_zero _

theorem fourierTerm_bound {n : ℕ} (hn : 0 < n) {a t : ℂ} {M : ℕ}
    (ha : ‖a‖ = 1) (ht : ‖t‖ ≤ (M:ℝ)) (j : ℕ) :
    |fourierTerm n a t j| ≤ 2 * (M:ℝ) := by
  have h : |(t / a^j).re| ≤ (M:ℝ) :=
    (Complex.abs_re_le_norm _).trans (by simpa [norm_div, norm_pow, ha] using ht)
  rw [fourierTerm, abs_div, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2),
    abs_of_nonneg (show 0 ≤ (n:ℝ) from Nat.cast_nonneg n)]
  exact le_trans (div_le_self (by positivity) (by exact_mod_cast hn : (1:ℝ) ≤ n))
    (mul_le_mul_of_nonneg_left h (by norm_num))

theorem floor_near (r : ℝ) : ‖(⌊r⌋ : ℂ) - (r : ℂ)‖ ≤ 1 := by
  rw [← Complex.ofReal_intCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith only [Int.lt_floor_add_one r],by linarith only [Int.floor_le r]⟩

theorem floor_bound {r : ℝ} {N : ℕ} (h : |r| ≤ (N : ℝ)) : (⌊r⌋).natAbs ≤ N+1 := by
  have e : |(⌊r⌋ : ℝ)| ≤ (N : ℝ) + 1 := by
    obtain ⟨lo,hi⟩ := abs_le.mp h
    exact abs_le.mpr ⟨by linarith only [lo, Int.lt_floor_add_one r],
      by linarith only [hi, Int.floor_le r]⟩
  have hi : |⌊r⌋| ≤ (N:ℤ) + 1 := by exact_mod_cast e
  obtain ⟨lo,up⟩ := abs_le.mp hi
  omega

section
variable {V : Type*} [Fintype V]

def fourierCoeffs (n : ℕ) (a t : V → ℂ) (j : ℕ) : ℝ :=
  ∑ v, fourierTerm n (a v) (t v) j

theorem fourierCoeffs_value {n : ℕ} (hn : 0 < n) {a : V → ℂ}
    (inj : Function.Injective a) (sep : ∀ v u, a v ≠ conj (a u))
    (root : ∀ v, a v ^ n = 1) (t : V → ℂ) (v : V) :
    (∑ j ∈ Finset.range n, (fourierCoeffs n a t j : ℂ) * a v ^ j) = t v := by
  simp only [fourierCoeffs, Complex.ofReal_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [fourierTerm_value hn (root v) (root _) (sep v _), inj.eq_iff]
  simp

theorem fourierCoeffs_bound {n M : ℕ} (hn : 0 < n) {a t : V → ℂ}
    (unit : ∀ v, ‖a v‖ = 1) (size : ∀ v, ‖t v‖ ≤ (M:ℝ)) (j : ℕ) :
    |fourierCoeffs n a t j| ≤ ((Fintype.card V * (2*M) : ℕ) : ℝ) := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine (Finset.sum_le_sum fun v _ => fourierTerm_bound hn (unit v) (size v) j).trans ?_
  simp

def roundingLimit (V : Type*) [Fintype V] (M : ℕ) := Fintype.card V * (2*M) + 1

theorem Fourier_rounding {n M : ℕ} (hn : 0 < n) {a t : V → ℂ}
    (inj : Function.Injective a) (sep : ∀ v u, a v ≠ conj (a u))
    (root : ∀ v, a v ^ n = 1) (unit : ∀ v, ‖a v‖ = 1)
    (size : ∀ v, ‖t v‖ ≤ (M:ℝ)) :
    ∃ c : ℕ → ℤ, (∀ j, (c j).natAbs ≤ roundingLimit V M) ∧
      ∀ v, ‖(∑ j ∈ Finset.range n, (c j : ℂ) * a v ^ j) - t v‖ ≤ n := by
  let r := fourierCoeffs n a t
  refine ⟨fun j => ⌊r j⌋, fun j => floor_bound (fourierCoeffs_bound hn unit size j), ?_⟩
  intro v
  have eval : (∑ j ∈ Finset.range n, (r j : ℂ) * a v ^ j) = t v :=
    fourierCoeffs_value hn inj sep root t v
  have each (j : ℕ) :
      ‖(⌊r j⌋ : ℂ) * a v ^ j - (r j : ℂ) * a v ^ j‖ ≤ 1 := by
    rw [← sub_mul, norm_mul,norm_pow,unit,one_pow,mul_one]
    exact floor_near _
  rw [← eval, ← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum fun j _ => each j).trans
  simp

end

#print axioms fourierCoeffs_value
#print axioms Fourier_rounding
end ConcreteF.CRT
