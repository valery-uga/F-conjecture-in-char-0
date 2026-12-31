import ObserveNear

/-! Coefficient bounds for a motion fixing a quadratic anchor. -/
open scoped Classical
open RatFunc (C X)
open RationalSections.LabelHeight (sub sub_const sub_var)
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 850000
variable {k : Type*} [Field k] {a b c r s t : k} {M ρ : ℝ} (v : AbsoluteValue k ℝ)

theorem near_linear (hr : v (r-1) ≤ ρ) (hs : v (s-1) ≤ ρ) (ht : v t ≤ ρ)
    (h : ρ ≤ 1) (ha : v a ≤ M) (hb : v b ≤ M) :
    v ((1-r*s)*b-2*r*s*t*a) ≤ 11*ρ*M := by
  have p := (v.nonneg _).trans ht
  have two : v (2:k) ≤ 2 := by
    simpa only [one_add_one_eq_two,map_one] using v.add_le 1 1
  have rs := near_product v hr h (near_flip v hs)
  have first : v ((1-r*s)*b) ≤ (ρ+2*ρ)*M := by
    rw [map_mul]
    exact mul_le_mul rs hb (v.nonneg _) (by positivity)
  have second : v (2*r*s*t*a) ≤ 2*2*2*ρ*M := by
    rw [map_mul]
    refine mul_le_mul ?_ ha (v.nonneg _) (by positivity)
    rw [map_mul]
    refine mul_le_mul ?_ ht (v.nonneg _) (by norm_num)
    rw [map_mul]
    refine mul_le_mul ?_ (near_two v hs h) (v.nonneg _) (by norm_num)
    rw [map_mul]
    exact mul_le_mul two (near_two v hr h) (v.nonneg _) (by norm_num)
  refine (map_sub_le_add v _ _).trans ?_
  linarith only [first,second]

theorem near_const (hr : v (r-1) ≤ ρ) (ht : v t ≤ ρ) (h : ρ ≤ 1)
    (ha : v a ≤ M) (hb : v b ≤ M) (hc : v c ≤ M) :
    v ((1-r)*c-r*t*(t*a+b)) ≤ 5*ρ*M := by
  have p := (v.nonneg _).trans ht
  have first : v ((1-r)*c) ≤ ρ*M := by
    rw [map_mul]
    exact mul_le_mul (near_flip v hr) hc (v.nonneg _) p
  have low : v (t*a+b) ≤ 2*M := by
    have l := v.add_le (t*a) b
    rw [map_mul] at l
    linarith only [l,mul_le_mul (ht.trans h) ha (v.nonneg _) zero_le_one,hb]
  have second : v (r*t*(t*a+b)) ≤ 2*ρ*(2*M) := by
    rw [map_mul,map_mul]
    exact mul_le_mul (mul_le_mul (near_two v hr h) ht (v.nonneg _) (by norm_num))
      low (v.nonneg _) (by positivity)
  refine (map_sub_le_add v _ _).trans ?_
  linarith only [first,second]

#print axioms near_linear
#print axioms near_const
end ConcreteF.Windows.Observe
