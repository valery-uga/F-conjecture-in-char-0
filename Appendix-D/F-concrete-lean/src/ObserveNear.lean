import ObserveLocal

/-! Coefficient bounds for a motion fixing a quadratic anchor. -/
open scoped Classical
open RatFunc (C X)
open RationalSections.LabelHeight (sub sub_const sub_var)
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 850000
variable {k : Type*} [Field k] {a b c r s t : k} {M ρ : ℝ} (v : AbsoluteValue k ℝ)

theorem fixed_offset (a b c : k) (s : kˣ) (t r : k) :
    poly a b c - C r * sub s t (poly a b c) =
      poly ((1-r*s.val^2)*a) ((1-r*s.val)*b-2*r*s.val*t*a)
        ((1-r)*c-r*t*(t*a+b)) := by
  simp only [poly,map_sub,map_one,map_mul,map_add,map_ofNat,map_pow,sub_const,sub_var]
  ring

theorem near_two (hs : v (s-1) ≤ ρ) (h : ρ ≤ 1) : v s ≤ 2 := by
  have l := v.add_le (s-1) 1
  rw [sub_add_cancel,map_one] at l
  linarith only [l,hs,h]

theorem near_flip (hr : v (r-1) ≤ ρ) : v (1-r) ≤ ρ := by
  rwa [←neg_sub,v.map_neg]

theorem near_product {x : ℝ} (hr : v (r-1) ≤ ρ) (h : ρ ≤ 1)
    (hs : v (1-s) ≤ x) : v (1-r*s) ≤ ρ + 2*x := by
  rw [show 1-r*s = (1-r)+r*(1-s) by ring]
  refine (v.add_le _ _).trans (add_le_add (near_flip v hr) ?_)
  rw [map_mul]
  exact mul_le_mul (near_two v hr h) hs (v.nonneg _) (by norm_num)

theorem near_lead (hr : v (r-1) ≤ ρ) (hs : v (s-1) ≤ ρ)
    (h : ρ ≤ 1) (ha : v a ≤ M) :
    v ((1-r*s^2)*a) ≤ 7*ρ*M := by
  have l := near_product v hs h (near_flip v hs)
  have p := near_product v hr h l
  rw [map_mul,pow_two]
  exact mul_le_mul (by linarith only [p]) ha (v.nonneg _) (by linarith only [p,v.nonneg (1-r*(s*s))])

#print axioms near_lead
end ConcreteF.Windows.Observe
