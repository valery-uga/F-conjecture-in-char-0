import ChartTable
import CRTJoint

/-!
# Finite parameter nets and the two relative actions

For a fixed ring of representatives, the base net uses a slope unit
and a translation. The plane net uses two translation coefficients,
a unit and a shift. Both lists precede any choice of a triangle.
-/
open scoped Classical
open RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.Motions
noncomputable section
namespace ConcreteF.SecondChart
variable {k O R : Type*} [Field k] [CommRing O] [CommRing R] [Nontrivial R]

abbrev DIndex (R : Type*) [CommRing R] := Rˣ × R
abbrev AIndex (R : Type*) [CommRing R] := Pt R × Rˣ × R
abbrev AData (k : Type*) := Pt k × k × k

variable (L : QuotientLift O k R)

def entry (r : R) := L.emb (L.lift r)
def liftUnit (r : Rˣ) : kˣ :=
  Units.mk0 (entry L r) ((L.reduces_lift (r : R)).ne_zero r.ne_zero)

def dData (i : DIndex R) : Pt k := (entry L i.1,entry L i.2)
def aData (i : AIndex R) : AData k :=
  ((entry L i.1.1,entry L i.1.2),entry L i.2.1,entry L i.2.2)

def dNet (i : DIndex R) : RatFunc k ≃ₐ[k] RatFunc k :=
  sub (liftUnit L i.1) (entry L i.2)

def aNet (i : AIndex R) : Posn k :=
  motion 1 (-(aData L i).2.2)
    (Units.mk0 (RatFunc.C (aData L i).2.1)
      ((map_ne_zero _).mpr (liftUnit L i.2.1).ne_zero))
    (sec (aData L i).1)

@[simp] theorem dNet_X (i : DIndex R) : dNet L i RatFunc.X = sec (dData L i) := by
  rw [dNet,sub_var]
  rfl

theorem aNet_apply (i : AIndex R) (R' : RatFunc k) :
    aNet L i R' =
      sec (aData L i).1 + RatFunc.C (aData L i).2.1 * V (-(aData L i).2.2) R' := rfl

theorem aNet_sec (i : AIndex R) (r : Pt k) :
    aNet L i (sec r) =
      sec (aData L i).1 + RatFunc.C (aData L i).2.1 *
      (RatFunc.C r.1 * (RatFunc.X-RatFunc.C (aData L i).2.2) + RatFunc.C r.2) := by
  simp only [aNet_apply,sec,lin,map_add (V _),map_mul (V _),C_fixed,
    V_X,map_neg,sub_eq_add_neg]

section
variable {x y z : Pt k} (h : Good x y z)

/-- Coefficients of d_T(X). -/
def dParams (x y z : Pt k) : Pt k :=
  (tauSlope x y z,tauSlope x y z * shift y z + tauIntercept x y z)

/-- Parameters of a_T in the order used by aNet. -/
def aParams (y z : Pt k) : AData k := (y,ell y z,shift y z)

/-- Coefficients of d_T^{-1}d'(X). -/
def dPoint (_h : Good x y z) (p : Pt k) : Pt k :=
  let d := dParams x y z
  (p.1/d.1,p.2 - (p.1/d.1)*d.2)

/-- Coefficients of (a_T^{-1}a)(R) for a linear input R. -/
def aPoint (_h : Good x y z) (p : AData k) (r : Pt k) : Pt k :=
  let α := (p.1.1-y.1)/ell y z
  let β := (p.1.2-y.2+shift y z*(p.1.1-y.1))/ell y z
  let γ := p.2.1/ell y z
  let δ := γ*(shift y z-p.2.2)
  (α + γ*r.1, β + δ*r.1 + γ*r.2)

theorem dPoint_eq (i : DIndex R) :
    sec (dPoint h (dData L i)) = (dT h).symm (dNet L i RatFunc.X) := by
  apply (dT h).injective
  rw [AlgEquiv.apply_symm_apply,dNet_X]
  simp only [sec,lin,map_add (dT h),map_mul (dT h),C_fixed,dT_X,
    dPoint,dParams,map_sub,map_add,map_mul,map_div₀]
  have n : RatFunc.C (tauSlope x y z) ≠ 0 := (map_ne_zero _).mpr h.tauSlope_ne
  field_simp
  ring

theorem aPoint_eq (i : AIndex R) (r : Pt k) :
    sec (aPoint h (aData L i) r) = (aT h)⁻¹ (aNet L i (sec r)) := by
  change _ = (aT h).symm _
  apply (aT h).injective
  rw [Equiv.apply_symm_apply,aNet_sec,aT_apply]
  simp only [sec,lin,map_add (V _),map_mul (V _),C_fixed,V_X,map_neg,
    aPoint,map_div₀,map_add,map_mul,map_sub]
  have n : RatFunc.C (ell y z) ≠ 0 := (map_ne_zero _).mpr h.ell_ne
  field_simp
  ring

theorem aT_inv_sec (r : Pt k) :
    sec (aPoint h (r,0,0) (0,0)) = (aT h)⁻¹ (sec r) := by
  change _ = (aT h).symm _
  apply (aT h).injective
  rw [Equiv.apply_symm_apply,aT_apply]
  simp only [sec,lin,map_add (V _),map_mul (V _),C_fixed,V_X,map_neg,
    aPoint,map_div₀,map_add,map_mul,map_sub,zero_div,zero_mul,
    mul_zero,add_zero]
  have n : RatFunc.C (ell y z) ≠ 0 := (map_ne_zero _).mpr h.ell_ne
  field_simp
  ring

end

theorem dNet_finite [Fintype R] : (Set.range (dNet L)).Finite :=
  Set.finite_range _

theorem aNet_finite [Fintype R] : (Set.range (aNet L)).Finite :=
  Set.finite_range _

omit [Nontrivial R] in
theorem dCount [Fintype R] :
    Fintype.card (DIndex R) ≤ Fintype.card R ^ 2 := by
  unfold DIndex
  rw [Fintype.card_prod,sq]
  exact Nat.mul_le_mul_right _ (Fintype.card_le_of_injective (fun x : Rˣ => x.val)
    Units.val_injective)

omit [Nontrivial R] in
theorem aCount [Fintype R] :
    Fintype.card (AIndex R) ≤ Fintype.card R ^ 4 := by
  unfold AIndex Pt
  rw [Fintype.card_prod,Fintype.card_prod,
    show Fintype.card R ^ 4 = (Fintype.card R * Fintype.card R) * Fintype.card R ^ 2 by ring]
  exact Nat.mul_le_mul_left _ (dCount (R := R))

#print axioms dPoint_eq
#print axioms aPoint_eq
#print axioms aT_inv_sec
#print axioms dCount
#print axioms aCount
end ConcreteF.SecondChart
