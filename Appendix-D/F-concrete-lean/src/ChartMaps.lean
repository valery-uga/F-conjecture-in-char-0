import ChartDefs

/-!
# Chart transitions for the second plane

A change of coordinates is an actual equivalence on rational sections.
We compute the two outer factors of Note A (2) and their action on the
anchors, the original plane and the common translation direction.
-/

open RationalSections RationalSections.LabelHeight
open scoped Classical
noncomputable section
namespace ConcreteF.SecondChart
variable {k : Type*} [Field k]
variable {x y z : k × k}

def aff (p u : RatFunc k) (n : u ≠ 0) : Equiv.Perm (RatFunc k) where
  toFun R := p + u * R
  invFun S := (S-p)/u
  left_inv R := by simp only [add_sub_cancel_left,mul_div_cancel_left₀ _ n]
  right_inv S := by simp only [mul_div_cancel₀ _ n,add_sub_cancel]

theorem aff_apply (p u : RatFunc k) (n : u ≠ 0) (R : RatFunc k) :
    aff p u n R = p + u * R := rfl

theorem aff_inv (p u : RatFunc k) (n : u ≠ 0) (R : RatFunc k) :
    (aff p u n).symm R = (R-p)/u := rfl

theorem aff_inv_height (p u : RatFunc k) (n : u ≠ 0) (T : Finset (RatFunc k)) :
    H (T.map (aff p u n).toEmbedding) = H T := by
  apply affine_invariant _ n
  intro a b
  rw [aff_apply,aff_apply,add_sub_add_left_eq_sub,mul_sub]

def V (b : k) : RatFunc k ≃ₐ[k] RatFunc k := sub 1 b

theorem V_X (b : k) : V b RatFunc.X = RatFunc.X + RatFunc.C b := by
  rw [V,sub_var,Units.val_one,map_one,one_mul]

theorem V_comp (b : k) (R : RatFunc k) : V (-b) (V b R) = R := by
  rw [V,V,sub_comp,one_mul,Units.val_one,one_mul,neg_add_cancel,Localization.subst_id]

def U (h : Good x y z) : RatFunc k ≃ₐ[k] RatFunc k :=
  sub (Units.mk0 (tauSlope x y z) h.tauSlope_ne) (tauIntercept x y z)

theorem U_X (h : Good x y z) : U h RatFunc.X = tau x y z := by
  rw [U,sub_var]
  rfl

def gT (h : Good x y z) : Equiv.Perm (RatFunc k) :=
  (U h).toEquiv.trans (aff (sec y) (sec z-sec y) (sub_ne_zero.mpr h.sec_ne.2.2))

def aT (h : Good x y z) : Equiv.Perm (RatFunc k) :=
  (V (-shift y z)).toEquiv.trans (aff (sec y) (RatFunc.C (ell y z))
    ((map_ne_zero _).mpr h.ell_ne))

def dT (h : Good x y z) : RatFunc k ≃ₐ[k] RatFunc k :=
  (U h).trans (V (shift y z))

variable (h : Good x y z)

theorem gT_apply (R : RatFunc k) :
    gT h R = sec y + (sec z-sec y) * U h R := rfl

theorem gT_inv (R : RatFunc k) :
    (gT h).symm R = (U h).symm ((R-sec y)/(sec z-sec y)) := rfl

theorem aT_apply (R : RatFunc k) :
    aT h R = sec y + RatFunc.C (ell y z)*V (-shift y z) R := rfl

theorem dT_apply (R : RatFunc k) : dT h R = V (shift y z) (U h R) := rfl

theorem dT_X :
    dT h RatFunc.X = lin (tauSlope x y z)
      (tauSlope x y z * shift y z + tauIntercept x y z) := by
  rw [dT_apply,U_X,tau,lin,map_add,map_mul,V_X]
  simp only [V,sub_const,lin,map_add,map_mul]
  ring

/-- Note A, formula (2). The rightmost map acts first. -/
theorem factor (R : RatFunc k) :
    gT h R = aT h (RatFunc.X * dT h R) := by
  rw [gT_apply,h.linear_side,aT_apply,map_mul,V_X,dT_apply,V_comp,map_neg,sub_eq_add_neg,
    mul_assoc]

/-- The chart pushes constant translations to translations parallel to the side. -/
theorem push_constant (s : k) (R : RatFunc k) :
    gT h (R + RatFunc.C s) = gT h R + RatFunc.C s*(sec z-sec y) := by
  rw [gT_apply,gT_apply,map_add,U,sub_const]
  ring

theorem gT_const (s : k) :
    gT h (RatFunc.C s) = sec y + RatFunc.C s*(sec z-sec y) := by
  rw [gT_apply,U,sub_const,mul_comm]

@[simp] theorem gT_zero : gT h 0 = sec y := by rw [gT_apply,map_zero,mul_zero,add_zero]

@[simp] theorem gT_one : gT h 1 = sec z := by
  rw [gT_apply,map_one,mul_one,add_sub_cancel]

@[simp] theorem gT_X : gT h RatFunc.X = fourth x y z := by
  rw [gT_apply,U_X,fourth]

theorem gT_linear (a b : k) :
    gT h (lin a b) =
    sec y + (sec z-sec y)*(RatFunc.C a * tau x y z + RatFunc.C b) := by
  rw [gT_apply,lin,map_add,map_mul,U_X]
  simp only [U,sub_const]

theorem gT_pole (a b : k) :
    gT h (poleLabel (pole x y z) a b) =
    sec y + RatFunc.C a*(sec z-sec y) +
      RatFunc.C (b*offset x y z / (pole x y z * ratio x y z)) := by
  rw [gT_apply,poleLabel,map_add,map_div₀,map_sub,U_X]
  simp only [U,sub_const,h.pole_step,map_div₀,map_mul]
  have hd : RatFunc.C (offset x y z) ≠ 0 := (map_ne_zero _).mpr h.off
  have hc : RatFunc.C (pole x y z) ≠ 0 := (map_ne_zero _).mpr h.pole_ne
  have ha : RatFunc.C (ratio x y z) ≠ 0 := (map_ne_zero _).mpr h.ratio_ne
  have hn := sub_ne_zero.mpr h.sec_ne.2.2
  field_simp
  ring

theorem gT_displaced : gT h (displaced (pole x y z)) = sec x := by
  rw [gT_apply,displaced,map_div₀,map_mul,map_sub (U h),U_X]
  simp only [U,sub_const,h.pole_step]
  rw [show 1-pole x y z = ratio x y z by unfold pole; ring,h.tau_eq,map_div₀,map_mul]
  have hd : RatFunc.C (offset x y z) ≠ 0 := (map_ne_zero _).mpr h.off
  have hc : RatFunc.C (pole x y z) ≠ 0 := (map_ne_zero _).mpr h.pole_ne
  have ha : RatFunc.C (ratio x y z) ≠ 0 := (map_ne_zero _).mpr h.ratio_ne
  have hn := sub_ne_zero.mpr h.sec_ne.2.2
  field_simp
  ring

theorem inv_x : (gT h).symm (sec x) = displaced (pole x y z) :=
  (gT h).symm_apply_eq.mpr (gT_displaced h).symm

theorem gT_height (T : Finset (RatFunc k)) :
    H (T.map (gT h).toEmbedding) = H T := by
  let m := sub_ne_zero.mpr h.sec_ne.2.2
  have e := aff_inv_height (sec y) (sec z-sec y) m
    (T.map (U h).toEquiv.toEmbedding)
  rw [Finset.map_map] at e
  exact e.trans (sub_invariant _ _ _)

theorem inv_height (T : Finset (RatFunc k)) :
    H (T.map (gT h).symm.toEmbedding) = H T := by
  have e := gT_height h (T.map (gT h).symm.toEmbedding)
  have mm : (gT h).symm.toEmbedding.trans (gT h).toEmbedding =
      Function.Embedding.refl (RatFunc k) := by ext R; simp
  rw [Finset.map_map,mm,Finset.map_refl] at e
  exact e.symm

#print axioms factor
#print axioms push_constant
#print axioms gT_displaced
#print axioms gT_pole
#print axioms inv_height
end ConcreteF.SecondChart
