import FRMomEnergyTable
import ChartOps

/-!
# Simultaneous affine transport on three rows

Fix a noncollinear triple with distinct slopes. For any new noncollinear
triple on the same rows, the three coordinates determine a unique affine
row map. Cyclic orders therefore give exactly the same table permutation.
-/

open scoped Classical
open RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.Motions
open ConcreteF.SecondChart (Good offset ratio pole det sec Bdd offset_mem)
noncomputable section
namespace ConcreteF.TriEnergy

variable {k : Type*} [Field k] {x y z : Pt k} {a b c : k}

def vary (x : Pt k) (a : k) : Pt k := (x.1,a)

def sideM (y z : Pt k) := (z.2-y.2)/(z.1-y.1)
def sideC (y z : Pt k) := y.2 - sideM y z * y.1

def gap (x y z : Pt k) (a b c : k) := offset (vary x a) (vary y b) (vary z c)

theorem gap_formula (x y z : Pt k) (a b c : k) :
    gap x y z a b c = a - pole x y z * b - ratio x y z * c := by
  unfold gap vary offset pole ratio SecondChart.ell
  dsimp
  ring

theorem gap_unique (x y z : Pt k) (b c : k) {a a' : k}
    (ha : gap x y z a b c = 0) (ha' : gap x y z a' b c = 0) : a = a' := by
  rw [gap_formula] at ha ha'
  linear_combination ha - ha'

theorem rotate_good (h : Good x y z) : Good y z x :=
  h.swap_left.swap_right

theorem gap_rotate (h : Good x y z) (a b c : k) :
    gap x y z a b c = 0 ↔ gap y z x b c a = 0 := by
  have z0 := SecondChart.det_eq
    (show (vary z c).1 ≠ (vary y b).1 from h.zy) (x := vary x a)
  have z1 := SecondChart.det_eq
    (show (vary x a).1 ≠ (vary z c).1 from h.xz) (x := vary y b)
  have e : det (vary x a) (vary y b) (vary z c) =
      det (vary y b) (vary z c) (vary x a) := by unfold det; ring
  rw [z0,z1] at e
  have eq := congrArg (fun t : k => t = 0) e
  have a0 : SecondChart.ell (vary y b) (vary z c) ≠ 0 := h.ell_ne
  have a1 : SecondChart.ell (vary z c) (vary x a) ≠ 0 := (rotate_good h).ell_ne
  simpa only [mul_eq_zero,a0,a1,false_or,gap] using eq.to_iff

theorem side_eval (x y z : Pt k) :
    sideM y z*x.1 + sideC y z = x.2 - offset x y z := by
  unfold sideC sideM offset ratio SecondChart.ell
  ring

theorem side_left (y z : Pt k) :
    sideM y z*y.1 + sideC y z = y.2 := by
  unfold sideC; ring

theorem side_right (y z : Pt k) (ne : z.1 ≠ y.1) :
    sideM y z*z.1 + sideC y z = z.2 := by
  unfold sideC sideM
  have nz := sub_ne_zero.mpr ne
  field_simp
  ring

def multiplier (h : Good x y z) (p : gap x y z a b c ≠ 0) : kˣ :=
  Units.mk0 (gap x y z a b c / offset x y z) (div_ne_zero p h.off)

def targetM (h : Good x y z) (p : gap x y z a b c ≠ 0) :=
  sideM (vary y b) (vary z c) - (multiplier h p:k)*sideM y z
def targetC (h : Good x y z) (p : gap x y z a b c ≠ 0) :=
  sideC (vary y b) (vary z c) - (multiplier h p:k)*sideC y z

def triMap (h : Good x y z) (p : gap x y z a b c ≠ 0) :=
  rowMap (targetM h p) (targetC h p) (multiplier h p)

theorem goes1 (h : Good x y z) (p : gap x y z a b c ≠ 0) :
    targetM h p*x.1 + targetC h p + (multiplier h p:k)*x.2 = a := by
  have e := side_eval x y z
  have f : sideM (vary y b) (vary z c)*x.1 + sideC (vary y b) (vary z c) =
      a - gap x y z a b c := side_eval (vary x a) _ _
  have g : (multiplier h p:k) * offset x y z = gap x y z a b c :=
    div_mul_cancel₀ _ h.off
  unfold targetM targetC
  linear_combination f - (multiplier h p:k)*e + g

theorem goes2 (h : Good x y z) (p : gap x y z a b c ≠ 0) :
    targetM h p*y.1 + targetC h p + (multiplier h p:k)*y.2 = b := by
  have e := side_left y z
  have f : sideM (vary y b) (vary z c)*y.1 + sideC (vary y b) (vary z c) =
      b := side_left _ _
  unfold targetM targetC
  linear_combination f - (multiplier h p:k)*e

theorem goes3 (h : Good x y z) (p : gap x y z a b c ≠ 0) :
    targetM h p*z.1 + targetC h p + (multiplier h p:k)*z.2 = c := by
  have e := side_right y z h.zy
  have f : sideM (vary y b) (vary z c)*z.1 + sideC (vary y b) (vary z c) =
      c := side_right _ _ h.zy
  unfold targetM targetC
  linear_combination f - (multiplier h p:k)*e

theorem triMap_goes (h : Good x y z) (p : gap x y z a b c ≠ 0) :
    triMap h p (sec x) = lin x.1 a ∧
    triMap h p (sec y) = lin y.1 b ∧ triMap h p (sec z) = lin z.1 c := by
  simp only [triMap,sec,rowMap_lin,goes1 h p,goes2 h p,goes3 h p,and_self]

theorem three_identify (h : Good x y z) {M M' C C' : k} {r r' : kˣ}
    (ex : M*x.1 + C + (r:k)*x.2 = M'*x.1 + C' + (r':k)*x.2)
    (ey : M*y.1 + C + (r:k)*y.2 = M'*y.1 + C' + (r':k)*y.2)
    (ez : M*z.1 + C + (r:k)*z.2 = M'*z.1 + C' + (r':k)*z.2) :
    rowMap M C r = rowMap M' C' r' := by
  have e : ((r:k) - (r':k))*det x y z = 0 := by
    unfold det
    linear_combination (z.1-y.1)*ex + (x.1-z.1)*ey + (y.1-x.1)*ez
  have rr : r = r' := Units.ext (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right h.det_ne))
  subst r'
  have m : (M-M') * (x.1-y.1) = 0 := by linear_combination ex - ey
  have mm := sub_eq_zero.mp ((mul_eq_zero.mp m).resolve_right (sub_ne_zero.mpr h.xy))
  subst M'
  have cc : C = C' := by linear_combination ex
  rw [cc]

theorem triMap_rotate (h : Good x y z) (p : gap x y z a b c ≠ 0)
    (t : gap y z x b c a ≠ 0) :
    triMap h p = triMap (rotate_good h) t :=
  three_identify h ((goes1 h p).trans (goes3 (rotate_good h) t).symm)
    ((goes2 h p).trans (goes1 (rotate_good h) t).symm)
    ((goes3 h p).trans (goes2 (rotate_good h) t).symm)

/-- Factor through the move on the opposite side. Its first factor only
uses the prescribed intercepts b,c and the original data. -/
def pre (h : Good x y z) (b c : k) : Posn k :=
  rowMap (sideM (vary y b) (vary z c) - sideM y z)
    (sideC (vary y b) (vary z c) - sideC y z) 1 *
  rowOp (sideM y z) (sideC y z) (Units.mk0 (offset x y z)⁻¹ (inv_ne_zero h.off))

theorem triMap_factor (h : Good x y z) (p : gap x y z a b c ≠ 0) :
    triMap h p = pre h b c * rowOp (sideM y z) (sideC y z) (Units.mk0 _ p) := by
  rw [pre,mul_assoc,← rowOp_mul]
  have rr : Units.mk0 (offset x y z)⁻¹ (inv_ne_zero h.off) *
      Units.mk0 (gap x y z a b c) p = multiplier h p := by
    apply Units.ext
    rw [Units.val_mul,Units.val_mk0,Units.val_mk0,multiplier,Units.val_mk0,div_eq_mul_inv,mul_comm]
  rw [rr,rowOp,rowMap_mul,Units.val_one,one_mul,one_mul,one_mul,triMap,targetM,targetC]
  congr 1 <;> ring

#print axioms triMap_goes
#print axioms triMap_rotate
#print axioms triMap_factor
end ConcreteF.TriEnergy
