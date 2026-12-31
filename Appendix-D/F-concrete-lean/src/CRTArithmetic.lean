import Growth
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Nat.Factorial.Basic

/-!
# An elementary calculus for the scalar arithmetic of weak approximation

For a starting bound t ≥ 2, record the number of nested calls to P.
The following rules require no large integer to be evaluated.
-/
open ExplicitCurve
namespace ConcreteF.CRT

theorem self_pow_le_P {x : ℕ} (h : 2 ≤ x) : x^x ≤ P x := by
  have le : x*x ≤ x^20 := by
    rw [← Nat.pow_two]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  calc
    x^x ≤ (2^x)^x := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = 2^(x*x) := (Nat.pow_mul _ _ _).symm
    _ ≤ 2^(x^20) := Nat.pow_le_pow_right (by decide) le
    _ ≤ 2^(2^(x^20)) := Nat.lt_two_pow_self.le
    _ ≤ P x := Nat.lt_two_pow_self.le

/-- A certificate of an upper bound after k iterations. -/
structure Within (t k x : ℕ) : Prop where
  base : 2 ≤ t
  le : x ≤ repeatFn P.eval k t

namespace Within
variable {t k l x y : ℕ}

theorem start (ht : 2 ≤ t) (hx : x ≤ t) : Within t 0 x := ⟨ht,hx⟩

theorem single (ht : 2 ≤ t) (hx : x ≤ P t) : Within t 1 x := ⟨ht,hx⟩

theorem weaken (h : Within t k x) (hy : y ≤ x) : Within t k y :=
  ⟨h.base,hy.trans h.le⟩

theorem grow (h : Within t k x) (hk : k ≤ l) : Within t l x :=
  ⟨h.base,h.le.trans (repeat_size P P (srefl _) hk (Nat.le_refl t))⟩

theorem applyP (h : Within t k x) : Within t (k+1) (P x) :=
  ⟨h.base,P.mono h.le⟩

theorem increase (h : Within t k x) {z : ℕ}
    (hz : z ≤ (repeatFn P.eval k t)^(repeatFn P.eval k t)) : Within t (k+1) z :=
  ⟨h.base,hz.trans (self_pow_le_P (h.base.trans (repeat_size_grows P t k)))⟩

theorem pow (h : Within t k x) (g : Within t l y) : Within t (k+l+1) (x^y) := by
  have a := h.grow (Nat.le_add_right k l)
  have b := g.grow (Nat.le_add_left l k)
  have pos : 0 < repeatFn P.eval (k+l) t :=
    Nat.lt_of_lt_of_le (by decide : 0 < 2) (h.base.trans (repeat_size_grows P t _))
  exact a.increase ((Nat.pow_le_pow_left a.le _).trans (Nat.pow_le_pow_right pos b.le))

theorem factorial (h : Within t k x) : Within t (k+1) x.factorial :=
  h.increase ((Nat.factorial_le_pow x).trans (self_power h.le))

theorem mul (h : Within t k x) (g : Within t l y) : Within t (k+l+1) (x*y) := by
  have a := h.grow (Nat.le_add_right k l)
  have b := g.grow (Nat.le_add_left l k)
  have ht := h.base.trans (repeat_size_grows P t (k+l))
  refine a.increase ((Nat.mul_le_mul a.le b.le).trans ?_)
  rw [← Nat.pow_two]
  exact Nat.pow_le_pow_right (by omega) ht

theorem add (h : Within t k x) (g : Within t l y) : Within t (k+l+1) (x+y) := by
  have a := h.grow (Nat.le_add_right k l)
  have b := g.grow (Nat.le_add_left l k)
  let u := repeatFn P.eval (k+l) t
  have hu : 2 ≤ u := h.base.trans (repeat_size_grows P t (k+l))
  apply a.increase
  calc
    x+y ≤ u+u := Nat.add_le_add a.le b.le
    _ = 2*u := (Nat.two_mul u).symm
    _ ≤ u*u := Nat.mul_le_mul_right _ hu
    _ = u^2 := (Nat.pow_two _).symm
    _ ≤ u^u := Nat.pow_le_pow_right (by omega) hu

theorem pay (h : Within t k x) (hk : k ≤ t) : x ≤ E t :=
  h.le.trans (repeat_size P P (srefl _)
    (hk.trans (Nat.le_self_pow (by have := h.base; omega) _)) (Nat.le_refl t))

end Within
#print axioms Within.pay
end ConcreteF.CRT
