import StarsCert

/-!
# Quantitative choices for the two-center comparison

The inverse error Z is the scalar-depth cutoff for Row.tests. Taking
Z²+1 steps of seven field operations fits in the same upper bound as
the row test. All ratio requests use this bound, with its reciprocal
as the permitted initial drift.
-/

open ExplicitCurve (P E)
noncomputable section
namespace ConcreteF.TwoCenter

def depth (t : ℕ) := E (E (E t))

def limit (t : ℕ) := Row.cap (Row.wide t)

def steps (t : ℕ) := (limit t)^2+1

def error (t : ℕ) : ℝ := (limit t : ℝ)⁻¹

variable {u t : ℕ}

theorem steps_room {z : ℕ} (hz : 100 ≤ z) : z + 7*(z^2+1) ≤ P z := by
  have a := Nat.mul_le_mul_right z hz
  have b := Nat.mul_le_mul_right (z^2) hz
  rw [← sq] at a
  rw [← pow_succ' z 2, show (2:ℕ)+1=3 from rfl] at b
  exact (show z + 7*(z^2+1) ≤ z^3 by omega).trans (Row.Sc.pow_le_P hz (by decide))

theorem limit_ge (ht : 100 ≤ t) : 100 ≤ limit t :=
  ht.trans (((P.grows t).trans (P.grows _)).trans
    ((Row.seed_lower (Row.wide t)).trans (Row.seed_le_cap _)))

theorem cost (ht : 100 ≤ t) : limit t + 7*steps t ≤ depth t :=
  (steps_room (limit_ge ht)).trans (Row.need_wide ht)

theorem small_error (hu : 100 ≤ u) (ut : u ≤ t) : error t ≤ ((u:ℝ)^8)⁻¹ := by
  have a : u ≤ Row.seed (Row.wide t) :=
    ut.trans (((P.grows t).trans (P.grows _)).trans (Row.seed_lower _))
  have h : u^8 ≤ limit t :=
    (Nat.pow_le_pow_left a 8).trans ((Row.Sc.pow_le_P (hu.trans a) (by decide)).trans
      (Budget.ground_le_E _))
  have pos : 0 < (u:ℝ) := Nat.cast_pos.mpr (by omega)
  exact inv_anti₀ (pow_pos pos 8) (by exact_mod_cast h)

private theorem drift_aux {A D : ℕ} (pa : 100 ≤ A) (p : A^2 ≤ D) :
    (D:ℝ)⁻¹ ≤ ((A:ℝ)⁻¹)^2 := by
  have pos : 0 < (A:ℝ) := Nat.cast_pos.mpr (by omega)
  rw [inv_pow]
  exact inv_anti₀ (pow_pos pos 2) (by exact_mod_cast p)

theorem drift (ht : 100 ≤ t) : (depth t : ℝ)⁻¹ ≤ (error t)^2 := by
  have a := cost ht
  unfold steps at a
  have p : (limit t)^2 ≤ depth t := by omega
  exact drift_aux (limit_ge ht) p

theorem row_rate (ht : 100 ≤ t) : 4*error t ≤ Row.precisionAt t := by
  let z := Row.seed (Row.wide t)
  have hz : 100 ≤ z :=
    ht.trans (((P.grows t).trans (P.grows _)).trans (Row.seed_lower _))
  have h : 8*z ≤ limit t := by
    have p := Nat.mul_le_mul_right z hz
    rw [← sq] at p
    exact (show 8*z ≤ z^2 by omega).trans
      ((Row.Sc.pow_le_P hz (by decide)).trans (Budget.ground_le_E _))
  have a : 0 < (z:ℝ) := Nat.cast_pos.mpr (by omega)
  have b : 0 < (limit t:ℝ) := Nat.cast_pos.mpr (by have := limit_ge ht; omega)
  change 4*(limit t:ℝ)⁻¹ ≤ ((↑(2*z:ℕ)):ℝ)⁻¹
  push_cast
  field_simp
  linarith only [show (8:ℝ)*z ≤ limit t by exact_mod_cast h]

private theorem count_aux {A : ℕ} (h : 100 ≤ A) :
    0 < (A:ℝ)⁻¹ ∧ (A:ℝ)⁻¹ ≤ 1 ∧ 1 < ((↑(A^2+1:ℕ)):ℝ)*((A:ℝ)⁻¹)^2 := by
  have a : 0 < (A:ℝ) := Nat.cast_pos.mpr (by omega)
  have b : (1:ℝ) ≤ A := by exact_mod_cast (show 1 ≤ A by omega)
  refine ⟨by positivity,inv_le_one_of_one_le₀ b,?_⟩
  push_cast
  field_simp
  linarith

theorem count (ht : 100 ≤ t) :
    0 < error t ∧ error t ≤ 1 ∧ 1 < (steps t:ℝ)*(error t)^2 :=
  count_aux (limit_ge ht)

theorem clip_cost {v e : ℝ} (hv : 2048 ≤ v) (small : e ≤ (v^8)⁻¹) :
    2/(1/8:ℝ)^2 * (Real.sqrt ((v^4)⁻¹+4*e)+(2+v^4)*(4*e)) ≤ v⁻¹/2 := by
  have hp : 0 < v := by linarith
  have v2 : 2048 ≤ v^2 := hv.trans (by nlinarith)
  have v4 : 2048 ≤ v^4 := hv.trans (le_self_pow₀ (by linarith : 1 ≤ v) (by decide))
  have a : Real.sqrt ((v^4)⁻¹+4*e) ≤ 2/v^2 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,(add_le_add_right (mul_le_mul_of_nonneg_left small
      (by norm_num : (0:ℝ) ≤ 4)) _).trans ?_⟩
    field_simp
    linarith only [v4]
  have b : (2+v^4)*(4*e) ≤ 1/v^2 := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left small
      (by norm_num : (0:ℝ) ≤ 4)) (by positivity : 0 ≤ 2+v^4)).trans ?_
    field_simp
    linarith only [mul_le_mul_of_nonneg_right v2 (by positivity : 0 ≤ v^4),v4]
  refine (mul_le_mul_of_nonneg_left (add_le_add a b) (by norm_num : (0:ℝ) ≤ 2/(1/8:ℝ)^2)).trans ?_
  field_simp
  linarith only [hv]

theorem high_cost {v : ℝ} (hv : 2048 ≤ v) :
    (v^12)⁻¹ ≤ (v⁻¹/2)*((1/8:ℝ)/(2*v^4))^2 := by
  have hp : 0 < v := by linarith
  have v3 : 2048 ≤ v^3 := hv.trans (le_self_pow₀ (by linarith : 1 ≤ v) (by decide))
  field_simp
  linarith only [v3]

#print axioms cost
#print axioms clip_cost
#print axioms high_cost
end ConcreteF.TwoCenter
