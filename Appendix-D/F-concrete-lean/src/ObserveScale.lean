import ObserveWidth

/-! Bounds valid for both the complex and finite absolute values. -/
open scoped Classical
open RatFunc (C)
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 700000
variable {k I A : Type*} [Field k] [Fintype I] {n : ℕ} {r : ℝ}
    {h : RatFunc k} {w : A → RatFunc k} (v : AbsoluteValue k ℝ)

def cost (v : AbsoluteValue k ℝ) (a b c : k) :=
  (1 + v (b+c) + v (b*c)) * v (((a-b)*(a-c))⁻¹)

theorem coeff_bound {x y z : k} (a b c : k) (hx : v x ≤ r) (hy : v y ≤ r) (hz : v z ≤ r) :
    v (coeff x y z a b c) ≤ cost v a b c * r := by
  rw [coeff,div_eq_mul_inv,map_mul,cost,mul_right_comm _ _ r]
  apply mul_le_mul_of_nonneg_right _ (v.nonneg _)
  refine (v.add_le _ _).trans ?_
  refine (add_le_add (map_sub_le_add v _ _) le_rfl).trans ?_
  rw [map_mul,map_mul,add_mul,add_mul,one_mul]
  exact add_le_add (add_le_add hz (mul_le_mul_of_nonneg_left hy (v.nonneg _)))
    (mul_le_mul_of_nonneg_left hx (v.nonneg _))

omit [Fintype I] in
theorem parts_bound (b : BasisData h w I) {R : ℝ}
    (cap : ∀ i j l, cost v (b.p i) (b.p j) (b.p l) ≤ R)
    (small : ∀ a, v (b.x a) ≤ r ∧ v (b.y a) ≤ r ∧ v (b.z a) ≤ r) (i j l : I) (a : A) :
    v (b.parts i j l a) ≤ R*r := by
  obtain ⟨hx,hy,hz⟩ := small a
  exact (coeff_bound v _ _ _ hx hy hz).trans
    (mul_le_mul_of_nonneg_right (cap i j l) ((v.nonneg _).trans hx))

theorem scale (b : BasisData h w I) {R : ℝ} (hR : 0 ≤ R) (hr : 0 ≤ r)
    (cap : ∀ i j l, cost v (b.p i) (b.p j) (b.p l) ≤ R)
    (small : ∀ a, v (b.x a) ≤ r ∧ v (b.y a) ≤ r ∧ v (b.z a) ≤ r)
    (i : I) (u z : Draw A I n) :
    v (b.delta i u z) ≤ 2 * (Fintype.card I:ℝ)^2 * n * (R*r) :=
  delta_bound v b i u z (mul_nonneg hR hr) (parts_bound v b cap small i)

#print axioms scale
end ConcreteF.Windows.Observe
