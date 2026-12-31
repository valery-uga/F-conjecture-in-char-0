import FRDrawDefs

/-!
# Integral incidence data on a commutative ring

We evaluate the kernel-checked Eisenstein determinant table of FullProof.
The sole condition on ζ is its monic quadratic relation. No division by
1 - ζ is used, and reductions over 3 are included.
-/
open scoped Classical Matrix
open RationalSections.Rooted RationalSections.Blocks.IntegralHesse
noncomputable section
namespace ConcreteF.Final
variable {R : Type*} [CommRing R] {ζ : R}

def tripleMat (u v w : Vec3 R) : Mat3 R :=
  Matrix.of fun i j => ![u,v,w] j i

theorem evalPair_add (ζ : R) (a b : Pair) :
    evalPair ζ (plus a b) = evalPair ζ a + evalPair ζ b := by
  simp [evalPair, plus]
  ring

theorem evalPair_sub (ζ : R) (a b : Pair) :
    evalPair ζ (minus a b) = evalPair ζ a - evalPair ζ b := by
  simp [evalPair, minus]
  ring

theorem evalPair_mul (hz : ζ^2 + ζ + 1 = 0) (a b : Pair) :
    evalPair ζ (times a b) = evalPair ζ a * evalPair ζ b := by
  simp [evalPair, times]
  linear_combination -(a.2:R) * (b.2:R) * hz

theorem evalPair_unit (hz : ζ^2 + ζ + 1 = 0) {a : Pair} (ha : unity a) :
    IsUnit (evalPair ζ a) := by
  have uz : IsUnit ζ := isUnit_iff_exists_inv.mpr
    ⟨-1-ζ, by linear_combination -hz⟩
  have us : IsUnit (1+ζ) := by
    rw [show 1+ζ = -ζ^2 by linear_combination hz]
    exact (uz.pow 2).neg
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [evalPair, uz, us, show -1-ζ = ζ^2 by linear_combination -hz,
      ← sub_eq_add_neg]

theorem hcol_evaluation (hz : ζ^2 + ζ + 1 = 0) (i j k : Hesse) :
    (tripleMat (hcol ζ i) (hcol ζ j) (hcol ζ k)).det = evalPair ζ (triple i j k) := by
  rw [Matrix.det_fin_three]
  simp [tripleMat, hcol, triple, dot, cross, evalPair_add, evalPair_sub, evalPair_mul hz]
  ring

theorem hcol_general (hz : ζ^2 + ζ + 1 = 0) {i j k : Hesse} (g : general i j k) :
    IsUnit (tripleMat (hcol ζ i) (hcol ζ j) (hcol ζ k)).det := by
  rw [hcol_evaluation hz]
  apply evalPair_unit hz
  simpa only [if_pos g] using table i j k

theorem hcol_line (hz : ζ^2 + ζ + 1 = 0) {i j k : Hesse} (g : ¬ general i j k) :
    (tripleMat (hcol ζ i) (hcol ζ j) (hcol ζ k)).det = 0 := by
  have t := table i j k
  rw [if_neg g] at t
  rw [hcol_evaluation hz, t]
  simp [evalPair]

theorem tripleMat_mul (M : Mat3 R) (u v w : Vec3 R) :
    M * tripleMat u v w = tripleMat (M *ᵥ u) (M *ᵥ v) (M *ᵥ w) := by
  ext i j
  fin_cases j <;> rfl

theorem tripleMat_eq {M N : Mat3 R} {u v w : Vec3 R}
    (hu : IsUnit (tripleMat u v w).det)
    (a : M *ᵥ u = N *ᵥ u) (b : M *ᵥ v = N *ᵥ v) (c : M *ᵥ w = N *ᵥ w) :
    M = N := by
  apply ((Matrix.isUnit_iff_isUnit_det _).mpr hu).mul_right_cancel
  rw [tripleMat_mul, tripleMat_mul, a, b, c]

set_option maxHeartbeats 2000000 in
theorem partner_general : ∀ i j k m : Hesse, general i j k → i ≠ m → j ≠ m →
    ¬general i j m → general m j k ∧ general i m k := by
  decide +kernel

omit [CommRing R] in
private theorem update₀ (u v w t : Vec3 R) :
    (tripleMat u v w).updateCol 0 t = tripleMat t v w := by
  ext i j
  fin_cases j <;> rfl

omit [CommRing R] in
private theorem update₁ (u v w t : Vec3 R) :
    (tripleMat u v w).updateCol 1 t = tripleMat u t w := by
  ext i j
  fin_cases j <;> rfl

omit [CommRing R] in
private theorem update₂ (u v w t : Vec3 R) :
    (tripleMat u v w).updateCol 2 t = tripleMat u v t := by
  ext i j
  fin_cases j <;> rfl

/-- Cramer's rule in homogeneous coordinates. The third coordinate of the
Cramer numerator vanishes, and all the other displayed factors are units. -/
theorem partner_columns (hz : ζ^2 + ζ + 1 = 0) {i j k m : Hesse} (g : general i j k)
    (im : i ≠ m) (jm : j ≠ m) (bad : ¬general i j m) :
    ∃ a b c : R, IsUnit a ∧ IsUnit b ∧ IsUnit c ∧
      a • hcol ζ i + b • hcol ζ j = c • hcol ζ m := by
  obtain ⟨g₁,g₂⟩ := partner_general i j k m g im jm bad
  let T := tripleMat (hcol ζ i) (hcol ζ j) (hcol ζ k)
  let v := T.cramer (hcol ζ m)
  have a : IsUnit (v 0) := by
    unfold v T
    rw [Matrix.cramer_apply, update₀]
    exact hcol_general hz g₁
  have b : IsUnit (v 1) := by
    unfold v T
    rw [Matrix.cramer_apply, update₁]
    exact hcol_general hz g₂
  have c : v 2 = 0 := by
    unfold v T
    rw [Matrix.cramer_apply, update₂]
    exact hcol_line hz bad
  refine ⟨v 0, v 1, T.det, a, b, hcol_general hz g, ?_⟩
  rw [← Matrix.mulVec_cramer]
  change _ = T *ᵥ v
  funext l
  change v 0 * hcol ζ i l + v 1 * hcol ζ j l = ∑ k, T l k * v k
  rw [Fin.sum_univ_three, c, mul_zero, add_zero, mul_comm (v 0), mul_comm (v 1)]
  rfl

#print axioms partner_columns
end ConcreteF.Final
