import FRDrawDefs

/-!
# The pole parameter on a finite ring

On slope differences that are units, the parameter is defined by exactly
the expression that occurs before reduction.
-/
noncomputable section
namespace ConcreteF.Final

variable {R : Type*} [CommRing R]

def poleAt (x y z : Pt R) : R := 1 - (x.1 - y.1) * Ring.inverse (z.1 - y.1)

theorem poleAt_units {x y z : Pt R} (xy : IsUnit (x.1 - y.1))
    (xz : IsUnit (x.1 - z.1)) (zy : IsUnit (z.1 - y.1)) :
    IsUnit (poleAt x y z) ∧ IsUnit (poleAt x y z - 1) := by
  constructor
  · have t : poleAt x y z = -(x.1-z.1) * Ring.inverse (z.1-y.1) := by
      unfold poleAt
      linear_combination -(Ring.mul_inverse_cancel (z.1-y.1) zy)
    rw [t]
    exact xz.neg.mul zy.ringInverse
  · rw [poleAt, sub_right_comm, sub_self, zero_sub]
    exact (xy.mul zy.ringInverse).neg

end ConcreteF.Final
