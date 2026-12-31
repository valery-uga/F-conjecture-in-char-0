import StarsScalars
import Growth

/-!
# A single P step pays for the choices in Note H

All the integer choices are in fact bounded by the 125th power of a
seed x dominating 100, the reciprocal tolerance and the number of rows.
-/
open ExplicitCurve
noncomputable section
namespace ConcreteF.Row.Sc

variable {α : ℝ} {n x : ℕ}

theorem pow_le_P (hx : 100 ≤ x) {k : ℕ} (hk : k ≤ 125) : x^k ≤ P x := by
  have hp : 0 < x := by omega
  have hsq : k ≤ x^2 := by
    exact hk.trans ((by decide : 125 ≤ 100^2).trans (Nat.pow_le_pow_left hx _))
  have le : x*k ≤ x^20 := by
    calc
      x*k ≤ x*x^2 := Nat.mul_le_mul_left _ hsq
      _ = x^3 := by ring
      _ ≤ x^20 := Nat.pow_le_pow_right hp (by decide)
  calc
    x^k ≤ (2^x)^k := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = 2^(x*k) := (Nat.pow_mul _ _ _).symm
    _ ≤ 2^(x^20) := Nat.pow_le_pow_right (by decide) le
    _ ≤ 2^(2^(x^20)) := Nat.lt_two_pow_self.le
    _ ≤ P x := Nat.lt_two_pow_self.le

section
variable (ha : α ∈ Set.Ioc (0:ℝ) 1) (hx : 100 ≤ x) (inv : α⁻¹ ≤ (x:ℝ))

include ha hx inv in
theorem a_inv_le : (a α)⁻¹ ≤ (x:ℝ)^3 := by
  have h : (256:ℝ) ≤ (x:ℝ)^2 := by
    exact_mod_cast (show 256 ≤ x^2 from (by decide : 256 ≤ 100^2).trans (Nat.pow_le_pow_left hx _))
  rw [a,inv_div,div_eq_mul_inv]
  calc
    _ ≤ (x:ℝ)^2 * x := mul_le_mul h inv (inv_nonneg.mpr ha.1.le) (by positivity)
    _ = _ := by ring

include hx in
private theorem hundred : (100000:ℝ) ≤ (x:ℝ)^3 := by
  exact_mod_cast (show 100000 ≤ x^3 from (by decide : 100000 ≤ 100^3).trans (Nat.pow_le_pow_left hx _))

include ha hx inv

theorem theta_poly : Θ α ≤ x^25 := by
  have h := ha.1
  have p := a_pos ha
  rw [Θ, Nat.ceil_le,Nat.cast_pow,div_eq_mul_inv,mul_inv,← inv_pow]
  calc
    _ ≤ (x:ℝ)^3*(x*((x:ℝ)^3)^7) := by gcongr; exact hundred hx; exact a_inv_le ha hx inv
    _ = _ := by ring

theorem m_poly : M α ≤ x^35 := by
  have h := ha.1
  have p := a_pos ha
  have t : (Θ α:ℝ) ≤ (x:ℝ)^25 := by exact_mod_cast theta_poly ha hx inv
  rw [M, Nat.ceil_le,Nat.cast_pow,div_eq_mul_inv,mul_inv,← inv_pow]
  calc
    _ ≤ (x:ℝ)^3*x^25*(x*((x:ℝ)^3)^2) := by gcongr; exact hundred hx; exact a_inv_le ha hx inv
    _ = _ := by ring

theorem n_poly : N α ≤ x^108 := by
  have h := ha.1
  have t : (M α:ℝ) ≤ (x:ℝ)^35 := by exact_mod_cast m_poly ha hx inv
  have q : (1000:ℝ) ≤ (x:ℝ)^2 := by
    exact_mod_cast (show 1000 ≤ x^2 from (by decide : 1000 ≤ 100^2).trans (Nat.pow_le_pow_left hx _))
  rw [N,Nat.ceil_le,Nat.cast_pow,div_eq_mul_inv]
  calc
    _ ≤ (x:ℝ)^2*((x:ℝ)^35)^3*x := by gcongr
    _ = _ := by ring

theorem theta_le : Θ α ≤ P x := (theta_poly ha hx inv).trans (pow_le_P hx (by decide))
theorem m_le : M α ≤ P x := (m_poly ha hx inv).trans (pow_le_P hx (by decide))
theorem n_le : N α ≤ P x := (n_poly ha hx inv).trans (pow_le_P hx (by decide))

variable (size : n ≤ x)
include size

theorem eps_inv_poly : (eps α n)⁻¹ ≤ (x:ℝ)^61 := by
  have h := ha.1
  have p := a_pos ha
  have const : (10:ℝ)^12 ≤ (x:ℝ)^6 := by
    exact_mod_cast (show 10^12 ≤ x^6 from (by decide : 10^12 ≤ 100^6).trans (Nat.pow_le_pow_left hx _))
  have n₁ : (n:ℝ)+1 ≤ (x:ℝ)^2 := by
    have h1 : n+1 ≤ x^2 := by
      have h2 := Nat.mul_le_mul_right x hx
      rw [sq]
      omega
    exact_mod_cast h1
  rw [eps,inv_div,div_eq_mul_inv,mul_inv,← inv_pow]
  calc
    _ ≤ (x:ℝ)^6*((x:ℝ)^2)^12 * (x*((x:ℝ)^3)^10) := by
      gcongr
      exact a_inv_le ha hx inv
    _ = _ := by ring

theorem eps_inv_le : (eps α n)⁻¹ ≤ (P x:ℝ) :=
  (eps_inv_poly ha hx inv size).trans (by exact_mod_cast pow_le_P hx (by decide : 61 ≤ 125))

theorem changes_le : changes α n ≤ P x := by
  have f : (4:ℝ) ≤ (x:ℝ) := by exact_mod_cast (show 4 ≤ x by omega)
  have po := eps_pos ha n
  apply le_trans _ (pow_le_P hx (by decide : 62 ≤ 125))
  rw [changes,Nat.ceil_le,Nat.cast_pow,div_eq_mul_inv]
  calc
    _ ≤ (x:ℝ) * x^61 := mul_le_mul f (eps_inv_poly ha hx inv size) (by positivity) (by positivity)
    _ = _ := by ring

theorem steps_le : steps α n ≤ P x := by
  have f : (4:ℝ) ≤ (x:ℝ) := by exact_mod_cast (show 4 ≤ x by omega)
  have po := eps_pos ha n
  have s : ⌈4*(n:ℝ)/(eps α n)^2⌉₊ ≤ x^124 := by
    rw [Nat.ceil_le,Nat.cast_pow,div_eq_mul_inv,←inv_pow]
    have u := eps_inv_poly ha hx inv size
    calc
      _ ≤ (x:ℝ) * x * ((x:ℝ)^61)^2 := by gcongr
      _ = _ := by ring
  apply le_trans _ (pow_le_P hx (by decide : 125 ≤ 125))
  have h : 1 ≤ x^124 := Nat.one_le_pow _ _ (by omega)
  rw [steps, pow_succ x 124]
  refine (Nat.add_le_add h s).trans ?_
  rw [← Nat.mul_two]
  exact Nat.mul_le_mul_left _ (by omega)

end
#print axioms n_le
#print axioms steps_le
#print axioms eps_inv_le
end ConcreteF.Row.Sc
