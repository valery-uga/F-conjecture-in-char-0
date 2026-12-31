import ObliqueQuartetPair

/-!
# The chart of the common oblique pole

Multiplication by X/(X-c) takes the row through the origin to the
multiples of X. In this chart the action fixing the row becomes
a dilation on the base conjugated by multiplication by X.
-/

open scoped Classical
open RatFunc (C X)
open RationalSections.LabelHeight (lin)
open ConcreteF.Final ConcreteF.Motions ConcreteF.SecondChart ConcreteF.TriEnergy
noncomputable section
namespace ConcreteF.ObliqueQuartet

variable {k : Type*} [Field k] {c w : k} {d : ℕ}

def n (c : k) : Posn k :=
  Motions.scale (Units.mk0 (X/(X-C c)) (div_ne_zero RatFunc.X_ne_zero (PolePair.X_nonzero c)))

theorem n_apply (c : k) (R : RatFunc k) : n c R = X/(X-C c)*R := rfl

theorem n_line (a c : k) : n c (sec (a,-a*c)) = C a * X := by
  have den := PolePair.X_nonzero c
  simp only [n_apply,sec,lin,map_mul,map_neg]
  field_simp
  ring

theorem n_partner (a c : k) : n c (sec (0,a-c)) = partner a c := by
  simp only [n_apply,sec,lin,map_zero,zero_mul,zero_add,partner]
  ring

theorem small_n (hc : C c ∈ opSet w d) : small w (d+2) (n c) := by
  apply small_scale
  exact opSet_div (opSet_X _ _) (opSet_sub (opSet_X _ _) hc)

theorem n_inv_timesX (c : k) (R : RatFunc k) :
    (n c)⁻¹ (timesX R) = (X-C c)*R := by
  apply (n c).injective
  refine ((n c).apply_symm_apply (timesX R)).trans ?_
  rw [timesX_apply,n_apply,← mul_assoc,div_mul_cancel₀ _ (PolePair.X_nonzero c)]

theorem n_conj (c : k) (r : kˣ) :
    n c * rowOp (-c) 0 r * (n c)⁻¹ = timesX * Child.base c r * timesX⁻¹ := by
  suffices eq : n c * rowOp (-c) 0 r * (n c)⁻¹ * timesX = timesX * Child.base c r by
    rw [← eq,mul_inv_cancel_right]
  ext1 R
  rw [Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,
    Equiv.Perm.mul_apply,n_inv_timesX,Child.row_apply,neg_neg,mul_zero,map_zero,zero_add]
  have prod : Child.base c r ((X-C c)*R) =
      (Child.base c r X-Child.base c r (C c))*Child.base c r R := by
    simp only [Child.base_apply,map_mul,map_sub]
  rw [prod,Child.base_X,Child.base_C,add_sub_cancel_left,n_apply,timesX_apply,map_inv₀]
  have den := PolePair.X_nonzero c
  have nr : C r.val ≠ 0 := (map_ne_zero _).mpr r.ne_zero
  field_simp

#print axioms n_line
#print axioms n_partner
#print axioms small_n
#print axioms n_conj
end ConcreteF.ObliqueQuartet
