import QuadraticExclusion

/-!
# A base return about a different line

A row dilation whose slope is different from the supporting slope
turns the original translation into a translation differing from
it by a nonzero constant. This direction is always transverse.
-/
open scoped Classical
open RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.Motions
open ConcreteF.SecondChart
open RatFunc (C)
noncomputable section
namespace ConcreteF.Crossed

variable {k : Type*} [Field k] {x y z : Pt k} {m c : k} {r : kˣ} {w : k} {n : ℕ}

def skew (m : k) (y z : Pt k) := z.2-y.2-m*(z.1-y.1)
def image (m c : k) (r : kˣ) (y z : Pt k) :=
  rowOp m c r (sec z) - rowOp m c r (sec y)

theorem turn (m c : k) (r : kˣ) (y z : Pt k) (s : k) :
    rowOp m c r * Row.motion (sec z-sec y) s * (rowOp m c r)⁻¹ =
      Row.motion (image m c r y z) s := by
  rw [mul_inv_eq_iff_eq_mul]
  ext1 R
  simp only [Equiv.Perm.mul_apply,Row.motion,translation_apply,image,rowOp,rowMap,
    motion_apply,Units.val_mk0,map_add,map_mul,map_sub,sub_const]
  ring

theorem formula (m c : k) (r : kˣ) (y z : Pt k) :
    sec y-sec z + image m c r y z = C ((r.val-1)*skew m y z) := by
  simp only [image,sec,rowOp_lin]
  simp only [lin,skew,map_add,map_mul,map_sub,map_one]
  ring

theorem right (h : Good x y z) : skew (sideM y x) y z ≠ 0 := by
  have e : skew (sideM y x) y z = offset z y x := by
    unfold skew
    linear_combination -(side_eval z y x) + (side_left y x)
  rw [e]
  exact h.swap_ends.off

theorem left (h : Good x y z) : skew (sideM z x) y z ≠ 0 := by
  have e : skew (sideM z x) y z = -offset y z x := by
    unfold skew
    linear_combination (side_eval y z x) - (side_left z x)
  rw [e]
  exact neg_ne_zero.mpr h.swap_left.swap_right.off

theorem off (a : Good x y z) (nz : skew m y z ≠ 0) (ne : r ≠ 1) (c : k) :
    ¬runs 0 (sec z-sec y) (sec y-sec z + image m c r y z) := by
  rintro ⟨s,e⟩
  rw [formula,zero_add] at e
  have nr : r.val-1 ≠ 0 := sub_ne_zero.mpr (fun h => ne (Units.ext h))
  have nn : C s ≠ 0 := left_ne_zero_of_mul
    (e.symm.trans_ne ((map_ne_zero _).mpr (mul_ne_zero nr nz)))
  exact Quadratic.varying a ⟨(r.val-1)*skew m y z/s,by rw [map_div₀,e,mul_div_cancel_left₀ _ nn]⟩

theorem simple (m c : k) (r : kˣ) (y z : Pt k) :
    isSection (sec y-sec z + image m c r y z) := by
  rw [formula]
  exact ⟨0,(r.val-1)*skew m y z,by simp [lin]⟩

theorem short (hy : Bdd w n y) (hz : Bdd w n z)
    (hm : C m ∈ opSet w n) (hr : C r.val ∈ opSet w n) (c : k) :
    sec y-sec z + image m c r y z ∈ opSet w (n+4) := by
  rw [formula,skew,map_mul,map_sub,map_one,map_sub,map_mul,map_sub,map_sub]
  exact opSet_mul (opSet_mono _ (by omega) (opSet_sub hr (opSet_one _ _)))
    (opSet_sub (opSet_mono _ (by omega) (opSet_sub hz.2 hy.2))
      (opSet_mul (opSet_mono _ (by omega) hm) (opSet_sub hz.1 hy.1)))

#print axioms turn
#print axioms off
end ConcreteF.Crossed
