import PolePartner

/-!
# Coordinates of the two Hesse partners in the child chart

The last vertex is the constant 1. The amplitudes are the residue of
the first partner and its multiple by the slope ratio of the second.
-/
open scoped Classical
open ConcreteF.Final ConcreteF.SecondChart ConcreteF.Motions
open RationalSections.LabelHeight
open RatFunc (C)
noncomputable section
namespace ConcreteF.ManyPole.Ray

variable {k : Type*} [Field k] {w : k} {x y z j l : Pt k} {n : ℕ}

def direction (a : Good x y z) (j : Pt k) := (ratio j y z-1)/residue a j
def other (a : Good x y z) (j l : Pt k) := ratio l z j * residue a j

theorem partner_one (a : Good x y z) (g : Good j y z) :
    gT a (point 1 (pole x y z) (direction a j) (residue a j)) = sec j := by
  rw [point,direction,mul_div_cancel₀ _ (nonzero a g),add_sub_cancel,gT_from_plane]

theorem point_scale (c q h r : k) :
    point 1 c q (r*h) = 1 + C r * (point 1 c q h - 1) := by
  simp only [point,poleLabel,map_add,map_one,map_mul,div_eq_mul_inv]
  ring

theorem other_ne (a : Good x y z) (g : Good j y z) (nl : l.1 ≠ z.1) :
    other a j l ≠ 0 :=
  mul_ne_zero (div_ne_zero (sub_ne_zero.mpr nl) (sub_ne_zero.mpr g.xz)) (nonzero a g)

theorem partner_two (a : Good x y z) (g : Good j y z)
    (onRay : runs (sec z) (sec j-sec z) (sec l)) (hm : small w n (gT a)) :
    gT a (point 1 (pole x y z) (direction a j) (other a j l)) = sec l := by
  rw [other,point_scale,hm.line,gT_one,partner_one a g]
  exact (line_ratio g.xz onRay).symm

theorem residue_low (a : Good x y z) (hx : Bdd w n x) (hy : Bdd w n y)
    (hz : Bdd w n z) (hj : Bdd w n j) : low w (n+6) (residue a j) := by
  have r : low w (n+2) (ratio x y z) := ratio_mem hx hy hz
  have c : low w (n+3) (pole x y z) := pole_mem hx hy hz
  have o : low w (n+4) (SecondChart.offset j y z) := offset_mem hj hy hz
  have v : low w (n+4) (SecondChart.offset x y z) := offset_mem hx hy hz
  exact (o.mul (c.mul (r.up (by omega)))).div (v.up (by omega))

theorem direction_low (a : Good x y z) (hx : Bdd w n x) (hy : Bdd w n y)
    (hz : Bdd w n z) (hj : Bdd w n j) : low w (n+7) (direction a j) := by
  have r : low w (n+2) (ratio j y z) := ratio_mem hj hy hz
  exact ((r.sub (low.one _ _)).up (by omega : n+3 ≤ n+6)).div (residue_low a hx hy hz hj)

theorem other_low (a : Good x y z) (hx : Bdd w n x) (hy : Bdd w n y)
    (hz : Bdd w n z) (hj : Bdd w n j) (hl : Bdd w n l) : low w (n+7) (other a j l) := by
  have r : low w (n+2) (ratio l z j) := ratio_mem hl hz hj
  exact (r.up (by omega : n+2 ≤ n+6)).mul (residue_low a hx hy hz hj)

theorem other_constant (a : Good x y z) {r : Pt k}
    (onLine : runs (sec y) (sec z-sec y) (sec r)) :
    gT a (C (ratio r y z)) = sec r := by
  rw [gT_const]
  exact (line_ratio a.zy onLine).symm

theorem extra_ne (a : Good x y z) {r : Pt k}
    (onLine : runs (sec y) (sec z-sec y) (sec r)) (ne : sec r ≠ sec y) : ratio r y z ≠ 0 := by
  intro eq
  have e := other_constant a onLine
  rw [eq,map_zero,gT_zero] at e
  exact ne e.symm

#print axioms other_constant
#print axioms partner_two
end ConcreteF.ManyPole.Ray
