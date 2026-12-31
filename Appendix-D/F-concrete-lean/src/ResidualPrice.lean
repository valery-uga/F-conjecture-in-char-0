import ResidualMotion

/-!
# Quantitative cell tolerances

Suppose the bound B dominates all tested scalar norms, inverse
radii, the number of complex coordinates, and reciprocal tolerances.
The common displacement B⁻⁵ then controls the cost of changing the
partition, the atom masses, and every translated test simultaneously.
-/
noncomputable section
namespace ConcreteF.TriEnergy.Residual.Price

variable {B r t a b m : ℝ}

theorem small (big : 100 ≤ B) : 0 ≤ (B^3)⁻¹ ∧ (B^3)⁻¹ ≤ 1/2 := by
  have h : 1 ≤ B := by linarith
  have l : B ≤ B^3 := le_self_pow₀ h (by decide)
  exact ⟨by positivity,by rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith)⟩

theorem cost (big : 100 ≤ B) (hm : m ≤ B) (ht : B⁻¹ ≤ t) :
    8*m*(B^3)⁻¹ ≤ t := by
  have p : 0 < B := by linarith
  refine le_trans ?_ ht
  rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  calc
    8*m ≤ B^2 := by nlinarith only [big,hm]
    _ = B⁻¹*B^3 := by field_simp

theorem hit (big : 100 ≤ B) (hr : B⁻¹ ≤ r) :
    (B^5)⁻¹ ≤ (B^3)⁻¹*r := by
  have p : 0 < B := by linarith
  have h : 1 ≤ B := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hr (by positivity))
  rw [← mul_inv,← pow_succ]
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ h (by decide))

theorem single (big : 100 ≤ B) (hr : B⁻¹ ≤ r) : (B^5)⁻¹ ≤ r :=
  (inv_anti₀ (by linarith) (le_self_pow₀ (by linarith) (by decide))).trans hr

theorem atom (big : 100 ≤ B) (hr : B⁻¹ ≤ r) (ht : B⁻¹ ≤ t) :
    (B^5)⁻¹ ≤ t*r := by
  have p : 0 < B := by linarith
  have rp : 0 ≤ r := (by positivity : 0 ≤ B⁻¹).trans hr
  exact (hit big hr).trans (mul_le_mul_of_nonneg_right
    ((inv_anti₀ p (le_self_pow₀ (by linarith) (by decide))).trans ht) rp)

theorem motion (big : 100 ≤ B) (hr : B⁻¹ ≤ r) (ht : B⁻¹ ≤ t)
    (ha : a ≤ B) (hb : b ≤ B) :
    (a+b)*(B^5)⁻¹ ≤ t*r := by
  have p : 0 < B := by linarith
  refine le_trans ?_ (mul_le_mul ht hr (by positivity) ((by positivity : 0 ≤ B⁻¹).trans ht))
  rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  calc
    a+b ≤ B^2 := by nlinarith only [big,ha,hb]
    _ ≤ B^3 := pow_le_pow_right₀ (by linarith) (by decide)
    _ = B⁻¹ * B⁻¹ * B^5 := by field_simp

theorem finite (big : 100 ≤ B) (hr : B⁻¹ ≤ r) (ha : a ≤ B) (hb : b ≤ B) :
    max (a*(B^5)⁻¹) (b*(B^5)⁻¹) ≤ r := by
  have p : 0 < B := by linarith
  have one : B⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have h (x : ℝ) (hx : x ≤ B) : x*(B^5)⁻¹ ≤ r := by
    simpa using motion big hr one hx (show 0 ≤ B from p.le)
  exact max_le (h a ha) (h b hb)

#print axioms cost
#print axioms hit
#print axioms atom
#print axioms motion
#print axioms finite
end ConcreteF.TriEnergy.Residual.Price
