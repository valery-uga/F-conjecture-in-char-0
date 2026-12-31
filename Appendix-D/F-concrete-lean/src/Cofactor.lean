import CofactorRay

/-!
# The explicit integral separating divisor

The identity and nonnegativity on columns hold for every pair of input arrays.
Strict negativity on the objective follows from full row rank and separation
over the reals. The coefficients are defined before either hypothesis.
-/
open scoped Classical
noncomputable section
namespace ConcreteF

variable {I J : Type*} [Fintype I] [Fintype J]

namespace Minors

theorem weight_eq (A : J → I → ℤ) (h u : I → ℤ) :
    weight A h u =
      if (∀ j, 0 ≤ ∑ i, u i * A j i) ∧ (∑ i, u i * h i) < 0
      then -(∑ i, u i * h i) else 0 := by
  unfold weight
  rw [Finset.prod_boole]
  simp only [Finset.mem_univ, forall_const]
  by_cases pos : ∀ j, 0 ≤ ∑ i, u i * A j i
  · rw [if_pos pos, mul_one]
    by_cases neg : (∑ i, u i * h i) < 0
    · rw [if_pos ⟨pos,neg⟩, max_eq_right (neg_pos.mpr neg).le]
    · rw [if_neg (fun a => neg a.2), max_eq_left (neg_nonpos.mpr (le_of_not_gt neg))]
  · rw [if_neg pos, mul_zero, if_neg (fun a => pos a.1)]

theorem nonnegative (A : J → I → ℤ) (h u : I → ℤ) (j : J) :
    0 ≤ weight A h u * ∑ i, u i * A j i := by
  rw [weight_eq]
  split
  · next prop => exact mul_nonneg (neg_pos.mpr prop.2).le (prop.1 j)
  · rw [zero_mul]

theorem identity (A : J → I → ℤ) (h u : I → ℤ) :
    weight A h u * (∑ i, u i * h i) = -(weight A h u)^2 := by
  rw [weight_eq]
  split
  · rw [neg_mul, sq, neg_mul_neg]
  · rw [zero_mul, sq, zero_mul, neg_zero]

theorem evaluate (A : J → I → ℤ) (h a : I → ℤ) :
    (∑ i, minorDivisor A h i * a i) =
      ∑ o : Choice I J × Bool, weight A h (signed A o) * ∑ i, signed A o i * a i := by
  simp only [minorDivisor, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

end Minors

open Minors

theorem minorSquares_nonneg (A : J → I → ℤ) (h : I → ℤ) :
    0 ≤ minorSquares A h :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

/-- Nonnegativity on the generators and the negative sum of squares. -/
theorem minorDivisor_identity (A : J → I → ℤ) (h : I → ℤ) :
    (∀ j, 0 ≤ ∑ i, minorDivisor A h i * A j i) ∧
    (∑ i, minorDivisor A h i * h i) = -minorSquares A h := by
  constructor
  · intro j
    rw [Minors.evaluate]
    exact Finset.sum_nonneg (fun _ _ => Minors.nonnegative _ _ _ _)
  · rw [Minors.evaluate, minorSquares, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun _ _ => Minors.identity _ _ _)

/-- Section 11. The prescribed cofactor formula is nonnegative on all
columns, and strictly negative on the height vector. -/
theorem minorDivisor_spec (A : J → I → ℤ) (h : I → ℤ)
    (rank : ∀ x : I → ℝ, (∀ j, ∑ i, x i * (A j i : ℝ) = 0) → x = 0)
    (sep : ∃ x : I → ℝ, (∀ j, 0 ≤ ∑ i, x i * (A j i : ℝ)) ∧
      (∑ i, x i * (h i : ℝ)) < 0) :
    (∀ j, 0 ≤ ∑ i, minorDivisor A h i * A j i) ∧
    (∑ i, minorDivisor A h i * h i) = -minorSquares A h ∧
    0 < minorSquares A h := by
  obtain ⟨pos,eq⟩ := minorDivisor_identity A h
  refine ⟨pos,eq,?_⟩
  obtain ⟨o, ho, neg⟩ := Minors.exists_oriented A h rank sep
  apply Finset.sum_pos' (fun _ _ => sq_nonneg _)
  refine ⟨o, Finset.mem_univ _, ?_⟩
  rw [weight_eq, if_pos ⟨ho,neg⟩]
  exact pow_pos (neg_pos.mpr neg) _

#print axioms minorDivisor_identity
#print axioms minorDivisor_spec

end ConcreteF
