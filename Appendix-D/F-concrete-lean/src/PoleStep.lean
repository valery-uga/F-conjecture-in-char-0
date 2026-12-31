import PoleAffine
import FRPolePair

/-!
# A single step on a pole ray by two constant cross ratios

Write W = X-c. The rays start at z, with direction q+1/W.
For y and y' the two constants of the same color, the old amplitude
h and h+(y'-y)s share a point at pole c+s/(1-qs).
-/
open scoped Classical
open ConcreteF.SecondChart
open RationalSections.LabelHeight
open RatFunc (C X)
noncomputable section
namespace ConcreteF.ManyPole.Ray

set_option maxHeartbeats 750000
variable {k : Type*} [Field k]

def point (z c q h : k) := poleLabel c (z+h*q) h
def offset (q s : k) := s / (1-q*s)
def factor (y z h s : k) := h - (y-z)*s
def partner (z c q s r : k) : RatFunc k :=
  C z + C r * (C q * (X-C c)+1) / (C (1-q*s) * (X-C c) - C s)

theorem point_expr (z c q h : k) :
    point z c q h = C z + C h * (C q * (X-C c)+1) / (X-C c) := by
  have nc := PolePair.X_nonzero c
  rw [point,poleLabel,map_add,map_mul]
  field_simp
  ring

theorem point_in (z c q h : k) : InPole c (point z c q h) := ⟨_,_,rfl⟩
theorem point_varies {z c q h : k} (hm : h ≠ 0) : Varies (point z c q h) :=
  (poleLabel_varies _ _ _).mpr hm

variable {z y y' c q h s r : k}

theorem denominator (c : k) (ok : 1-q*s ≠ 0) :
    C (1-q*s) * (X-C c) - C s = C (1-q*s) * (X-C (c+offset q s)) := by
  have nn : C (1-q*s) ≠ 0 := (map_ne_zero _).mpr ok
  rw [offset,map_add,map_div₀,← sub_sub,mul_sub _ (X-C c),mul_div_cancel₀ _ nn]

theorem denom_ne (c : k) (ok : 1-q*s ≠ 0) :
    C (1-q*s) * (X-C c) - C s ≠ 0 := by
  rw [denominator _ ok]
  exact mul_ne_zero ((map_ne_zero _).mpr ok) (PolePair.X_nonzero _)

theorem partner_expr (z c r : k) (ok : 1-q*s ≠ 0) :
    partner z c q s r =
    poleLabel (c+offset q s) (z+r*q/(1-q*s)) (r/(1-q*s)^2) := by
  have nn : C (1-q*s) ≠ 0 := (map_ne_zero _).mpr ok
  have den := denom_ne c ok
  have m := denominator c ok
  rw [partner,poleLabel,map_add,map_div₀,map_div₀,map_pow,map_mul]
  have eq : X-C (c+offset q s) = (C (1-q*s)*(X-C c)-C s)/C (1-q*s) :=
    (eq_div_iff nn).mpr (by rw [m,mul_comm])
  rw [eq]
  rw [mul_comm (C (1-q*s))] at den
  field_simp [den,nn]
  simp only [map_sub,map_one,map_mul]
  ring

theorem partner_in (z c r : k) (ok : 1-q*s ≠ 0) :
    InPole (c+offset q s) (partner z c q s r) := ⟨_,_,partner_expr z c r ok⟩

theorem partner_varies (ok : 1-q*s ≠ 0) (nr : r ≠ 0) :
    Varies (partner z c q s r) := by
  rw [partner_expr _ _ _ ok,poleLabel_varies]
  exact div_ne_zero nr (pow_ne_zero _ ok)

theorem constant_ratio (z c y : k) (nh : h ≠ 0) (ok : 1-q*s ≠ 0) :
    (partner z c q s (factor y z h s)-C z) * (point z c q h-C y) =
      C (factor y z h s/h) * (partner z c q s (factor y z h s)-C y) *
        (point z c q h-C z) := by
  have hn : C h ≠ 0 := (map_ne_zero _).mpr nh
  have dn := denom_ne c ok
  have cn := PolePair.X_nonzero c
  simp only [point_expr,partner,map_div₀,add_sub_cancel_left]
  rw [mul_comm (C (1-q*s))] at dn
  field_simp [dn,cn,hn]
  simp only [factor,map_sub,map_mul,map_one]
  ring

theorem same (y y' z h s : k) :
    factor y' z (h+(y'-y)*s) s = factor y z h s := by
  unfold factor
  ring

#print axioms constant_ratio
#print axioms partner_varies
end ConcreteF.ManyPole.Ray
