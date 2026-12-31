import CRTArch
import CRTNorm

/-!
# Explicit numerator, denominator and arithmetic depth in weak approximation

The prescribed finite congruences are lifted to a. To achieve the prescribed
archimedean accuracy we add N(z+j), where N annihilates every quotient and
z comes from rounding. The numerator has one of J+1 different shifts j.
The denominator has the same local absolute values as the original
denominator H at the selected finite places.
-/
open scoped Classical NumberField
open NumberField
noncomputable section
namespace ConcreteF.CRT

def amplification (n N J E : ℕ) := 1 + N * ((2*n+J)*E)
def denominator (n N H J E : ℕ) := H * amplification n N J E

theorem amplification_pos (n N J E : ℕ) : 0 < amplification n N J E :=
  Nat.add_pos_left Nat.one_pos _

theorem amp_large {n N H J E : ℕ} (hh : 0 < H) :
    N * (2*n+J) * E < denominator n N H J E := by
  have h : 1 * amplification n N J E ≤ H * amplification n N J E :=
    Nat.mul_le_mul_right _ hh
  rw [Nat.one_mul] at h
  refine lt_of_lt_of_le ?_ h
  rw [Nat.mul_assoc,amplification]
  omega

theorem denominator_pos {n N H J E : ℕ} (hh : 0 < H) : 0 < denominator n N H J E :=
  Nat.mul_pos hh (amplification_pos n N J E)

def approxDepth (A : Type*) [Fintype A] (n N D J M : ℕ) :=
  liftDepth n N + (roundingLimit A (D*M) + 2*n + 2) + N + D + J + 4

variable {k : Type*} [Field k]

def numerator (a z : 𝓞 k) (N j : ℕ) : 𝓞 k := a + N * (z + j)
def candidate (a z : 𝓞 k) (N D j : ℕ) : k :=
  algebraMap (𝓞 k) k (numerator a z N j) / D

theorem candidate_eq (a z : 𝓞 k) (N D j : ℕ) :
    candidate a z N D j =
    (algebraMap (𝓞 k) k a + N * (algebraMap (𝓞 k) k z + j)) / D := by
  rw [candidate,numerator,map_add,map_mul,map_natCast,map_add,map_natCast]

theorem candidate_inj [CharZero k] (a z : 𝓞 k) {N D : ℕ} (hn : 0 < N) (hd : 0 < D) :
    Function.Injective (candidate a z N D) := by
  intro i j eq
  rw [candidate_eq, candidate_eq, div_left_inj' (by exact_mod_cast hd.ne' : (D:k) ≠ 0)] at eq
  have h := mul_left_cancel₀ (by exact_mod_cast hn.ne' : (N:k) ≠ 0) (add_left_cancel eq)
  exact Nat.cast_injective (R := k) (add_left_cancel h)

theorem candidate_small {A : Type*} [Fintype A] {w : k}
    {a z : 𝓞 k} {n N D J M j : ℕ}
    (ha : RatFunc.C (algebraMap (𝓞 k) k a) ∈ opSet w (liftDepth n N))
    (hz : RatFunc.C (algebraMap (𝓞 k) k z) ∈ opSet w (roundingLimit A (D*M) + 2*n + 2))
    (hj : j ≤ J) :
    RatFunc.C (candidate a z N D j) ∈ opSet w (approxDepth A n N D J M) := by
  let d := liftDepth n N + (roundingLimit A (D*M) + 2*n + 2) + N + D + J
  rw [candidate_eq,map_div₀,map_add,map_mul,map_natCast,map_add,map_natCast,map_natCast]
  have z' := opSet_mono w (show roundingLimit A (D*M) + 2*n + 2 ≤ d by unfold d; omega) hz
  have sum := opSet_add z' (opSet_mono w (by unfold d; omega) (nat_depth w j))
  have prod := opSet_mul (opSet_mono w (show N ≤ d+1 by unfold d; omega) (nat_depth w N)) sum
  have num := opSet_add (opSet_mono w (show liftDepth n N ≤ d+2 by unfold d; omega) ha) prod
  exact opSet_div num (opSet_mono w (show D ≤ d+3 by unfold d; omega) (nat_depth w D))

theorem scale_arch {D N M : ℕ} (hn : 0 < N) {t : ℂ} (ht : ‖t‖ ≤ M) :
    ‖(D:ℂ)*t/N‖ ≤ ((D*M : ℕ) : ℝ) := by
  rw [norm_div,norm_mul,norm_natCast,norm_natCast,Nat.cast_mul]
  exact (div_le_self (by positivity) (by exact_mod_cast hn : (1:ℝ) ≤ N)).trans
    (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _))

theorem shift_arch (a z : 𝓞 k) (v : InfinitePlace k) (t : ℂ)
    {n N D j J E : ℕ} (hn : 0 < N) (hd : N*(2*n+J)*E < D)
    (hj : j ≤ J) (he : 0 < E)
    (ha : ‖v.embedding (algebraMap (𝓞 k) k a)‖ ≤ (n:ℝ)*N)
    (hz : ‖v.embedding (algebraMap (𝓞 k) k z) - (D:ℂ)*t/N‖ ≤ n) :
    ‖v.embedding (candidate a z N D j) - t‖ < (E:ℝ)⁻¹ := by
  have ne : (N:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have de : 0 < D := Nat.zero_lt_of_lt hd
  have de' : (D:ℂ) ≠ 0 := by exact_mod_cast de.ne'
  let δ := v.embedding (algebraMap (𝓞 k) k z) - (D:ℂ)*t/N
  let q := v.embedding (algebraMap (𝓞 k) k a) + N * (δ + j)
  have eq : v.embedding (candidate a z N D j) - t = q / D := by
    simp only [candidate_eq,map_div₀,map_add,map_mul,map_natCast,q,δ]
    field_simp
    ring
  have estimate : ‖q‖ ≤ (N:ℝ)*(2*n+J) := by
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_natCast]
    have inner : ‖δ + j‖ ≤ (n:ℝ) + J := by
      refine (norm_add_le _ _).trans (add_le_add hz ?_)
      rw [norm_natCast]
      exact Nat.cast_le.mpr hj
    exact (add_le_add ha (mul_le_mul_of_nonneg_left inner (Nat.cast_nonneg N))).trans_eq (by ring)
  rw [eq,norm_div,norm_natCast,div_lt_iff₀ (by positivity : (0:ℝ) < D),
    ← div_eq_inv_mul,lt_div_iff₀ (by positivity : (0:ℝ) < E)]
  exact (mul_le_mul_of_nonneg_right estimate (Nat.cast_nonneg E)).trans_lt (by exact_mod_cast hd)

#print axioms candidate_inj
#print axioms candidate_small
#print axioms shift_arch
end ConcreteF.CRT
