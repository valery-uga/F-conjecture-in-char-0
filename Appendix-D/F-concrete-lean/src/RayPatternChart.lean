import RayPatternAlgebra

open scoped Classical
open RationalSections RationalSections.LabelHeight RationalSections.Compactness
noncomputable section
namespace ConcreteF.RayPattern
variable {k : Type*} [Field k] {h a p q r r' s : k}
namespace Data
variable (A : Data h a p q r r' s)
include A

theorem corner (c i : k) :
    RatFunc.C (coef a q s) * RatFunc.C (coef a p s) * U h c a p q s +
    (1-RatFunc.C (coef a q s))*(1-RatFunc.C (coef a p s))*W h c i r r' s =
      step h c (i+a) s := by
  have h1 : a*q/s * (a*p/s) * (h*s/(a*p*q)) = h/s*a := by
    field_simp [A.an,A.pn,A.qn,A.sn]
  have h2 : 1-a*q/s=r'/s := by
    field_simp [A.sn]
    linear_combination A.right
  have h3 : 1-a*p/s=r/s := by
    field_simp [A.sn]
    linear_combination A.left
  have h4 : (1-a*q/s)*(1-a*p/s)*(h*s/(r*r'))=h/s := by
    rw [h2,h3]
    field_simp [A.rn,A.rn',A.sn]
  unfold U W step coef
  rw [← mul_assoc (RatFunc.C (a*q/s) * _) _ (axis c),
      ← mul_assoc ((1-RatFunc.C (a*q/s)) * _) _ (dir c i)]
  rw [← map_mul, ← map_mul, h1]
  have hc (x : k) : 1 - RatFunc.C x = RatFunc.C (1-x) := by rw [map_sub,map_one]
  rw [hc,hc,← map_mul,← map_mul,h4]
  unfold dir
  rw [map_mul, map_add]
  ring

theorem u_interp (c z : k) :
    RatFunc.C (interp (coef a q s) (coef a p s) z)*U h c a p q s =
       point h c (interp (1/p) (1/q) z) := by
  have hz (l m : k) (u : RatFunc k) :
      RatFunc.C (interp l m z) * u =
      RatFunc.C l*u + (RatFunc.C m*u - RatFunc.C l*u)*RatFunc.C z := by
    simp only [interp,map_add,map_sub,map_mul]
    ring
  rw [hz,(A.u_eq c).1,(A.u_eq c).2]
  simp only [point,interp,map_add,map_mul,map_sub]
  ring

theorem w_interp (c i z : k) :
    (1-RatFunc.C (interp (coef a q s) (coef a p s) z))* W h c i r r' s =
      target h c i r r' z := by
  have hz (l m : k) (v : RatFunc k) :
      (1-RatFunc.C (interp l m z))*v =
      (1-RatFunc.C l)*v + ((1-RatFunc.C m)*v - (1-RatFunc.C l)*v)*RatFunc.C z := by
    simp only [interp,map_add,map_sub,map_mul]
    ring
  rw [hz,(A.w_eq c i).1,(A.w_eq c i).2]
  have eq : h*((r'-(r'-r)*z)/(r*r'))=h/r+(h/r'-h/r)*z := by
    field_simp [A.rn,A.rn']
    ring
  unfold step target
  rw [eq,map_add,map_mul,map_sub]
  ring

theorem no_exception {z : k} (hz : z ≠ r'/(r'-r)) :
    interp (coef a q s) (coef a p s) z ≠ 1 := by
  intro hz'
  apply hz
  apply (eq_div_iff (sub_ne_zero.mpr A.rr.symm)).mpr
  unfold interp coef at hz'
  have g1 : a*q/s = (s-r')/s := by rw [show a*q = s-r' by linear_combination -A.right]
  have g2 : a*p/s = (s-r)/s := by rw [show a*p = s-r by linear_combination -A.left]
  rw [g1,g2] at hz'
  field_simp [A.sn] at hz'
  linear_combination hz'

end Data
#print axioms Data.corner
#print axioms Data.w_interp
#print axioms Data.no_exception
end ConcreteF.RayPattern
