import SignedCutMoments
import SpectralDefs
import VecBasicNorm

/-!
# Toggling a cut component

The index type J can be any family of disjoint cuts for which the
corresponding operators satisfy the square-sum bound. The same estimate
works for the family of singletons and for a single arbitrary cut.
-/
open scoped Classical BigOperators
open ConcreteF.Final
noncomputable section
namespace ConcreteF.TriEnergy.Signed
open Spectral

variable {k G J : Type*} [Field k] [CommGroup G] [Fintype J]

def maskProd (y : J → G) (A : Cut J) := ∏ i, if A i then y i else 1

theorem mask_toggle (y : J → G) (A : Cut J) (j : J) :
    maskProd y (Signs.changed j A) = maskProd y A * y j ∨
    maskProd y A = maskProd y (Signs.changed j A) * y j := by
  have rest : (∏ i ∈ Finset.univ.erase j, if Signs.changed j A i then y i else 1) =
      ∏ i ∈ Finset.univ.erase j, if A i then y i else 1 := by
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Signs.changed,if_neg (Finset.mem_erase.mp hi).1]
  unfold maskProd
  rw [← Finset.prod_erase_mul _ (fun i => if A i then y i else 1) (Finset.mem_univ j),
      ← Finset.prod_erase_mul _ (fun i => if Signs.changed j A i then y i else 1)
        (Finset.mem_univ j), rest]
  have toggle : Signs.changed j A j = !(A j) := if_pos rfl
  cases h : A j <;> simp [toggle,h]

variable (T : Table k) (D : G →* Posn k)

theorem sq_drift (f : T.Point → ℝ) (hf : FiniteVec T f) (x y : G) :
    sqNorm T (shift T (D y) f - f) ≤
    2 * sqNorm T (shift T (D x) f - f) +
    2 * sqNorm T (shift T (D (x*y)) f - f) := by
  have left : rootNorm T (shift T (D y) f - f) =
      rootNorm T (shift T (D (x*y)) f - shift T (D x) f) := by
    rw [map_mul, shift_mul, rootNorm_shift_sub]
  have h := rootNorm_triangle T (hf.shift (D (x*y))) hf (hf.shift (D x))
  rw [← left, rootNorm_sub_comm T f] at h
  rw [← rootNorm_sq, ← rootNorm_sq, ← rootNorm_sq]
  have a := pow_le_pow_left₀ (rootNorm_nn T _) h 2
  linarith only [a,sq_nonneg (rootNorm T (shift T (D (x*y)) f - f) -
    rootNorm T (shift T (D x) f - f))]

theorem toggle_one (f : T.Point → ℝ) (hf : FiniteVec T f) (y : J → G) (j : J) :
    sqNorm T (shift T (D (y j)) f - f) ≤
    4 * (𝔼 A, sqNorm T (shift T (D (maskProd y A)) f - f)) := by
  let F (A : Cut J) := sqNorm T (shift T (D (maskProd y A)) f - f)
  have h (A : Cut J) : sqNorm T (shift T (D (y j)) f - f) ≤
      2*F A + 2*F (Signs.changed j A) := by
    unfold F
    rcases mask_toggle y A j with a|a
    · rw [a]
      exact sq_drift T D f hf _ _
    rw [a,add_comm]
    exact sq_drift T D f hf _ _
  have mean : (𝔼 A, F (Signs.changed j A)) = 𝔼 A, F A :=
    Fintype.expect_equiv (Signs.flipAt j) _ _ fun _ => rfl
  refine le_trans ?_ (show (𝔼 A, (2*F A + 2*F (Signs.changed j A))) =
      4 * (𝔼 A, F A) by
    rw [Finset.expect_add_distrib, ← Finset.mul_expect, ← Finset.mul_expect, mean]
    ring).le
  exact Finset.le_expect Finset.univ_nonempty (fun i _ => h i)

/-- The simultaneous estimate of Note F §6 directly in the group algebra. -/
theorem toggle (B : J → Op G) {b : T.Point → ℝ} (hb : FiniteVec T b)
    (y : J → G) {δ : ℝ}
    (controls : ∀ A : Cut J, rootNorm T (shift T (D (maskProd y A)) b - b) ≤ δ)
    (dom : ∀ f, FiniteVec T f →
      ∑ j, sqNorm T (applyOp T D (B j) f) ≤ sqNorm T f) :
    ∑ j, sqNorm T (shift T (D (y j)) (applyOp T D (B j) b) - applyOp T D (B j) b)
      ≤ 4 * δ^2 := by
  refine le_trans (Finset.sum_le_sum fun j _ => toggle_one T D _ (apply_finite T D (B j) hb)
    y j) ?_
  rw [← Finset.mul_sum, ← Finset.expect_sum_comm]
  refine mul_le_mul_of_nonneg_left (Finset.expect_le Finset.univ_nonempty ?_) (by norm_num)
  intro A _
  have cost := dom _ ((hb.shift (D (maskProd y A))).sub hb)
  simp only [map_sub,apply_shift] at cost
  exact cost.trans ((rootNorm_sq _ _).symm.le.trans
    (pow_le_pow_left₀ (rootNorm_nn _ _) (controls A) 2))

#print axioms mask_toggle
#print axioms toggle
end ConcreteF.TriEnergy.Signed
