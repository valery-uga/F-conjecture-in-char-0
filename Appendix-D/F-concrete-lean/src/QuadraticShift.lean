import FixedBase

/-!
# The quadratic side and the base dilation along the parent line

Conjugate translation of the quadratic difference Q by the row
operation fixing y and z. With parameter -r times the original
parameter the leading terms cancel. The remaining section is off
the parent direction exactly when r² differs from 1.
-/
open scoped Classical
open RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.Motions
open ConcreteF.SecondChart
open RatFunc (C X)
noncomputable section
namespace ConcreteF.Quadratic
set_option maxHeartbeats 850000
set_option maxRecDepth 3700

variable {k : Type*} [Field k] {x y z : Pt k} {r : kˣ}

def base (y z : Pt k) (r : kˣ) := rowOp (sideM y z) (sideC y z) r
def subAt (y z : Pt k) (r : kˣ) := sub r⁻¹ ((1-r.val)*sideM y z/r.val)
def q (x y z : Pt k) := fourth x y z - sec x
def back (y z : Pt k) (r : kˣ) (Q : RatFunc k) := -(C r.val)^2 * subAt y z r Q

theorem fixed (y z : Pt k) (r : kˣ) (ne : z.1 ≠ y.1) :
    base y z r (sec y) = sec y ∧ base y z r (sec z) = sec z := by
  simp only [base,sec,rowOp_lin,side_left,side_right y z ne,sub_self,mul_zero,add_zero,and_self]

theorem scaled (y z : Pt k) (r : kˣ) (ne : z.1 ≠ y.1) :
    C r.val * subAt y z r (sec z-sec y) = sec z-sec y := by
  obtain ⟨a,b⟩ := fixed y z r ne
  rw [map_sub,mul_sub]
  simp only [base,rowOp,rowMap,motion_apply,Units.val_mk0] at a b
  unfold subAt
  linear_combination b-a

theorem coefficient (a : Good x y z) :
    q x y z = -(C (offset x y z) + C (ratio x y z)*(sec z-sec y)) *
      (C (offset x y z) - C (pole x y z)*(sec z-sec y))/C (offset x y z) := by
  rw [q,a.fourth_eq,sub_right_comm,sub_self,zero_sub]
  conv_rhs =>
    lhs
    rw [a.offset_eq,pole,map_sub,map_one]
  ring

theorem residual (a : Good x y z) (r : kˣ) :
    q x y z + back y z r (q x y z) =
    C ((r.val^2-1)*offset x y z) +
      C ((1-r.val)*(pole x y z-ratio x y z)) * (sec z-sec y) := by
  have nz : C (offset x y z) ≠ 0 := (map_ne_zero _).mpr a.off
  have sc := scaled y z r a.zy
  rw [back,coefficient a]
  simp only [map_div₀,map_mul,map_neg,map_add,map_sub,map_pow,map_one]
  simp only [subAt,sub_const,map_sub] at sc ⊢
  field_simp
  linear_combination
    (C r.val*C (offset x y z)*(C (ratio x y z)-C (pole x y z)) -
      C (ratio x y z)*C (pole x y z)*
        (C r.val*(sub r⁻¹ ((1-r.val)*sideM y z/r.val) (sec z)-sub r⁻¹ ((1-r.val)*sideM y z/r.val) (sec y))+(sec z-sec y))) * sc

theorem conjugate (y z : Pt k) (r : kˣ) (Q : RatFunc k) (s : k) :
    base y z r * Row.motion Q (s * -r.val) * (base y z r)⁻¹ = Row.motion (back y z r Q) s := by
  rw [mul_inv_eq_iff_eq_mul]
  ext1 R
  simp only [Equiv.Perm.mul_apply,base,rowOp,rowMap,motion_apply,Units.val_mk0,
    Row.motion,translation_apply,map_add,map_mul,sub_const,map_neg,back,subAt]
  ring

#print axioms residual
#print axioms conjugate
end ConcreteF.Quadratic
