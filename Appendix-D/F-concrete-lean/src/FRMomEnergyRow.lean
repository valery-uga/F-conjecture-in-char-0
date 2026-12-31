import FRMomEnergyVec

/-!
# Row motions and the two energies of a triangle

Write the linear section a t + b as (a,b). The map on a fixed row is
b ↦ m a + c + r b, with no change to a. The subgroup fixing b=m a+c
pointwise is the multiplier action used in the energy.
-/

open scoped Classical BigOperators
open RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.Motions
noncomputable section
namespace ConcreteF.TriEnergy

variable {k : Type*} [Field k]

def rowMap (m c : k) (r : kˣ) : Posn k :=
  motion r⁻¹ (m/(r:k)) (Units.mk0 (RatFunc.C (r:k)) ((map_ne_zero _).mpr r.ne_zero))
    (RatFunc.C c)

theorem rowMap_lin (m c : k) (r : kˣ) (a b : k) :
    rowMap m c r (lin a b) = lin a (m*a + c + (r:k)*b) := by
  have nz : RatFunc.C (r:k) ≠ 0 := (map_ne_zero _).mpr r.ne_zero
  simp only [rowMap, motion_apply, lin, map_add, map_mul, sub_const, sub_var,
    Units.val_mk0, Units.val_inv_eq_inv_val, map_inv₀, map_div₀]
  field_simp
  ring

theorem rowMap_mul (m c : k) (r : kˣ) (n b : k) (s : kˣ) :
    rowMap m c r * rowMap n b s =
    rowMap (m + (r:k)*n) (c + (r:k)*b) (r*s) := by
  unfold rowMap
  rw [motion_mul]
  congr 1
  · simp only [Units.val_inv_eq_inv_val,Units.val_mul]
    have hr := r.ne_zero
    have hs := s.ne_zero
    field_simp
  · apply Units.ext
    simp [onUnit_val,sub_const]
  · simp [sub_const]

theorem rowMap_id : rowMap (0:k) 0 1 = 1 := by
  ext1 x
  simp [rowMap]

theorem rowMap_small {w m c : k} {r : kˣ} {d : ℕ}
    (hm : RatFunc.C m ∈ opSet w d) (hc : RatFunc.C c ∈ opSet w d)
    (hr : RatFunc.C (r:k) ∈ opSet w d) :
    small w (d+1) (rowMap m c r) := by
  apply small_motion
  · rw [Units.val_inv_eq_inv_val,map_inv₀]
    exact opSet_inv hr
  · rw [map_div₀]; exact opSet_div hm hr
  · exact opSet_mono _ (Nat.le_succ _) hr
  · exact opSet_mono _ (Nat.le_succ _) hc

def rowOp (m c : k) (r : kˣ) : Posn k :=
  rowMap ((1-(r:k))*m) ((1-(r:k))*c) r

theorem rowOp_one (m c : k) : rowOp m c 1 = 1 := by
  simp [rowOp,rowMap_id]

theorem rowOp_mul (m c : k) (r s : kˣ) :
    rowOp m c (r*s) = rowOp m c r * rowOp m c s := by
  unfold rowOp
  rw [rowMap_mul, Units.val_mul]
  congr 1 <;> ring

theorem rowOp_lin (m c : k) (r : kˣ) (a b : k) :
    rowOp m c r (lin a b) = lin a (m*a + c + (r:k)*(b - (m*a+c))) := by
  rw [rowOp, rowMap_lin]
  congr 1
  ring

theorem rowOp_small {w m c : k} {r : kˣ} {d : ℕ}
    (hm : RatFunc.C m ∈ opSet w d) (hc : RatFunc.C c ∈ opSet w d)
    (hr : RatFunc.C (r:k) ∈ opSet w d) :
    small w (d+3) (rowOp m c r) := by
  apply rowMap_small
  · rw [map_mul,map_sub,map_one]
    exact opSet_mul (opSet_sub (opSet_one _ _) hr) (opSet_mono w (Nat.le_succ _) hm)
  · rw [map_mul,map_sub,map_one]
    exact opSet_mul (opSet_sub (opSet_one _ _) hr) (opSet_mono w (Nat.le_succ _) hc)
  · exact opSet_mono _ (by omega) hr

variable (T : Table k)

def dilate (m c r : k) (f : T.Point → ℝ) : T.Point → ℝ :=
  if hr : r = 0 then 0 else shift T (rowOp m c (Units.mk0 r hr)) f

theorem dilate_zero (m c : k) (f : T.Point → ℝ) : dilate T m c 0 f = 0 := dif_pos rfl

theorem dilate_unit (m c : k) (r : kˣ) (f : T.Point → ℝ) :
    dilate T m c (r:k) f = shift T (rowOp m c r) f := by
  rw [dilate,dif_neg r.ne_zero,show Units.mk0 (r:k) r.ne_zero = r from Units.ext rfl]

theorem dilate_one (m c : k) (f : T.Point → ℝ) : dilate T m c 1 f = f := by
  simpa only [Units.val_one,rowOp_one,shift_one] using dilate_unit T m c 1 f

theorem dilate_mul (m c : k) (r s : k) (f : T.Point → ℝ) :
    dilate T m c (r*s) f = dilate T m c r (dilate T m c s f) := by
  by_cases er : r = 0
  · rw [er,zero_mul,dilate_zero,dilate_zero]
  by_cases es : s = 0
  · rw [es,mul_zero,dilate_zero,dilate,dif_neg er,shift_zero]
  rw [dilate,dif_neg (mul_ne_zero er es),dilate,dif_neg er,dilate,dif_neg es]
  rw [show Units.mk0 (r*s) (mul_ne_zero er es) = Units.mk0 r er * Units.mk0 s es from
    Units.ext rfl, rowOp_mul,shift_mul]

variable {A : Type*} [Fintype A]

/-- The two-coefficient energy from Note F, for one side. -/
def rowEnergy (q : A → ℝ) (x : A → k) (m c l u : k) (f : T.Point → ℝ) :=
  wgt q fun b => wgt q fun d =>
    sqNorm T (mix T q (fun a => dilate T m c (x a - l*x b - u*x d) f))

def pairEnergy (q : A → ℝ) (x : A → k) (m c : k) (f : T.Point → ℝ) :=
  wgt q fun b => sqNorm T (mix T q (fun a => dilate T m c (x a - x b) f))

theorem pairEnergy_eq {q : A → ℝ} (hq : IsLaw q) (x : A → k)
    (m c : k) (f : T.Point → ℝ) :
    pairEnergy T q x m c f = rowEnergy T q x m c 1 0 f := by
  simp only [pairEnergy,rowEnergy,one_mul,zero_mul,sub_zero,hq.const]

#print axioms rowMap_mul
#print axioms rowOp_mul
#print axioms rowOp_small
#print axioms dilate_mul
#print axioms pairEnergy_eq
end ConcreteF.TriEnergy
