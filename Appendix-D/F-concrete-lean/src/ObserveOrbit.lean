import ObserveInterpolation

/-! Translation and dilation of polynomials of degrees one and two. -/
open scoped Classical
open RatFunc (C X)
open RationalSections.LabelHeight (sub sub_const sub_var)
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 800000
variable {k : Type*} [Field k]

def poly (a b c : k) := C a * X^2 + C b * X + C c

def derivative (a b : k) := 2*C a * X + C b

theorem translate (a b c s : k) :
    sub 1 s (poly a b c) = orbit (poly a b c) (derivative a b) (C a) s := by
  simp only [poly,orbit,derivative,map_add,map_mul,map_pow,sub_const,sub_var,Units.val_one,map_one]
  ring

theorem dilate (a b c : k) (s : kˣ) :
    sub s 0 (poly a b c) = orbit (C c) (C b * X) (C a * X^2) s.val := by
  simp only [poly,orbit,map_add,map_mul,map_pow,sub_const,sub_var,map_zero]
  ring

theorem expand_star {a b c : k} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (u v w : k) :
    C (w/c)*C c + C (v/b)*(C b * X) + C (u/a)*(C a * X^2) = poly u v w := by
  rw [←mul_assoc,←mul_assoc (C (u/a)),←map_mul,←map_mul,←map_mul,
    div_mul_cancel₀ _ hc,div_mul_cancel₀ _ hb,div_mul_cancel₀ _ ha]
  unfold poly
  ring

theorem expand_star_line {b c : k} (hb : b ≠ 0) (hc : c ≠ 0) (v w : k) :
    C (w/c)*C c + C (v/b)*(C b * X) + C 0*(C 0 * (X : RatFunc k)^2) = poly 0 v w := by
  rw [←mul_assoc,←map_mul,←map_mul,div_mul_cancel₀ _ hc,div_mul_cancel₀ _ hb]
  simp [poly,add_comm]

theorem expand_line {b : k} (hb : b ≠ 0) (c v w : k) :
    C (v/b)*poly 0 b c + C ((w-(v/b)*c)/b)*derivative 0 b + C 0*C 0 = poly 0 v w := by
  have a := congrArg (C : k → RatFunc k) (div_mul_cancel₀ v hb)
  have d := congrArg (C : k → RatFunc k) (div_mul_cancel₀ (w-(v/b)*c) hb)
  simp only [map_sub,map_mul] at a d
  simp only [poly,derivative,map_zero]
  linear_combination X*a + d

theorem expand_quad [CharZero k] {a : k} (ha : a ≠ 0) (b c u v w : k) :
    let x := u/a
    let y := (v-x*b)/(2*a)
    let z := (w-x*c-y*b)/a
    C x*poly a b c + C y*derivative a b + C z*C a = poly u v w := by
  intro x y z
  have p := congrArg (C : k → RatFunc k) (show x*a = u from div_mul_cancel₀ _ ha)
  have q := congrArg (C : k → RatFunc k) (show y*(2*a) = v-x*b from
    div_mul_cancel₀ _ (mul_ne_zero (by norm_num) ha))
  have r := congrArg (C : k → RatFunc k) (show z*a = w-x*c-y*b from div_mul_cancel₀ _ ha)
  simp only [map_mul,map_sub,map_ofNat] at p q r
  unfold poly derivative
  linear_combination X^2*p + X*q + r

#print axioms expand_quad
end ConcreteF.Windows.Observe
