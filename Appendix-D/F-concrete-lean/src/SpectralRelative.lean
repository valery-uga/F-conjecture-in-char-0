import SpectralRequests
import SignedCutWindow

/-!
# Relative errors for the lifts in the two-place experiments

The arguments use only the axioms of an absolute value. They apply at
finite and infinite places with precisely the same quantitative tolerance.
-/

open scoped Classical BigOperators
noncomputable section
namespace ConcreteF.TriEnergy.Spectral

variable {k I : Type*} [Field k] (p : AbsoluteValue k ℝ)

theorem relative_to_one {x : k} {r : ℝ} (hx : p (x - 1) ≤ r) :
    p x ≤ 1+r := by
  have t := p.add_le (x-1) 1
  rw [sub_add_cancel,map_one] at t
  linarith only [hx,t]

theorem relative_inverse {x : k} {r : ℝ} (hr : r ≤ 1/2) (hx : p (x-1) ≤ r) :
    p (x⁻¹-1) ≤ 2*r := by
  have b := p.add_le (1-x) x
  rw [sub_add_cancel,map_one,map_sub_rev] at b
  have lo : 1/2 ≤ p x := by linarith only [b,hr,hx]
  have nz : x ≠ 0 := p.pos_iff.mp (by linarith only [lo])
  have e : p x * p (x⁻¹-1) ≤ r := by
    rw [← map_mul,mul_sub,mul_inv_cancel₀ nz,mul_one,map_sub_rev]
    exact hx
  linarith only [e,mul_le_mul_of_nonneg_right lo (p.nonneg (x⁻¹-1))]

theorem times_close {x y : k} {a b : ℝ}
    (h : p (x-1) ≤ a) (g : p (y-1) ≤ b) (hb : b ≤ 1) :
    p (x*y-1) ≤ 2*a+b := by
  have ia : 0 ≤ a := (p.nonneg _).trans h
  rw [show x*y-1 = (x-1)*y+(y-1) by ring]
  refine (p.add_le _ _).trans ?_
  rw [map_mul,mul_comm (2:ℝ)]
  exact add_le_add (mul_le_mul h ((relative_to_one p g).trans (by linarith))
    (p.nonneg _) ia) g

theorem prod_one (V : Finset I) (x : I → k) {r : ℝ}
    (hr : 0 ≤ r) (total : 2*(V.card:ℝ)*r ≤ 1)
    (small : ∀ i ∈ V, p (x i-1) ≤ r) :
    p ((∏ i ∈ V, x i)-1) ≤ 2*(V.card:ℝ)*r := by
  induction V using Finset.induction_on with
  | empty => simp
  | @insert i V hi ih =>
    rw [Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one] at total ⊢
    have lt : 2*(V.card:ℝ)*r ≤ 1 := by linarith only [total,hr]
    have prev := ih lt (fun j h => small j (Finset.mem_insert_of_mem h))
    rw [Finset.prod_insert hi]
    exact (times_close p (small _ (Finset.mem_insert_self _ _)) prev lt).trans_eq (by ring)

theorem prod_relative_real (V : Finset I) (x y : I → k) {r : ℝ}
    (hr : 0 ≤ r) (total : 2*(V.card:ℝ)*r ≤ 1)
    (small : ∀ i ∈ V, p (x i / y i - 1) ≤ r) :
    p ((∏ i ∈ V, x i)/(∏ i ∈ V,y i)-1) ≤ 2*(V.card:ℝ)*r := by
  rw [← Finset.prod_div_distrib]
  exact prod_one p V (fun i => x i / y i) hr total small

theorem prod_relative (V : Finset I) (x y : I → k) {m n : ℕ}
    (hm : V.card ≤ m) (hn : 0 < n)
    (small : ∀ i ∈ V, p (x i / y i - 1) ≤ 1/(100*(m:ℝ)*n)) :
    p ((∏ i ∈ V, x i)/(∏ i ∈ V,y i)-1) ≤ 1/(n:ℝ) := by
  have n1 : (1:ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have mp : 0 ≤ (m:ℝ) := Nat.cast_nonneg _
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have bound : 2*(V.card:ℝ)*(1/(100*(m:ℝ)*n)) ≤ 1/(n:ℝ) := by
    by_cases h : m = 0
    · simp [h]
    have p0 : 0 < (m:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
    have le : (V.card:ℝ) ≤ m := Nat.cast_le.mpr hm
    field_simp
    linarith
  have total := bound.trans (one_div_le_one_div_of_le zero_lt_one n1)
  rw [div_one] at total
  exact (prod_relative_real p V x y (by positivity) total small).trans bound

theorem ratio_relative_real {x y a b : k} {r : ℝ} (hr : r ≤ 1/2)
    (h : p (x/a-1) ≤ r) (g : p (y/b-1) ≤ r) :
    p ((x/y)/(a/b)-1) ≤ 4*r := by
  rw [div_div_div_comm,div_eq_mul_inv (x/a)]
  exact (times_close p h (relative_inverse p hr g) (by linarith)).trans_eq (by ring)

theorem ratio_relative {x y a b : k} {n : ℕ} (hn : 0 < n)
    (h : p (x/a-1) ≤ 1/(16*(n:ℝ))) (g : p (y/b-1) ≤ 1/(16*(n:ℝ))) :
    p ((x/y)/(a/b)-1) ≤ 1/(n:ℝ) := by
  have n1 : (1:ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have pos : 0 < (n:ℝ) := by linarith
  apply (ratio_relative_real p _ h g).trans
  · field_simp; norm_num
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

#print axioms prod_relative
#print axioms ratio_relative
end ConcreteF.TriEnergy.Spectral
