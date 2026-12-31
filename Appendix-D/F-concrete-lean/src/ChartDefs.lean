import MainTheorem

/-!
# The quadratic fourth section and its affine parameter

Section 5 of the exposition and Note A, Section 4. Throughout this file
a point of the coefficient plane has the slope in its first coordinate.
The only assumptions are the explicitly listed nondegeneracy tests.
-/

open RationalSections RationalSections.LabelHeight
noncomputable section
namespace ConcreteF.SecondChart

variable {k : Type*} [Field k]
variable (x y z : k × k)

def sec : RatFunc k := lin x.1 x.2

def ell : k := z.1 - y.1
def shift : k := (y.2 - z.2) / ell y z
def ratio : k := (x.1 - y.1) / ell y z
def pole : k := 1 - ratio x y z
def offset : k := x.2 - y.2 - ratio x y z * (z.2-y.2)
def det : k := (x.2-y.2)*(z.1-y.1) - (x.1-y.1)*(z.2-y.2)

def tauSlope : k := pole x y z * (x.1-y.1) / offset x y z
def tauIntercept : k := pole x y z * (x.2-y.2) / offset x y z
def tau : RatFunc k := lin (tauSlope x y z) (tauIntercept x y z)

def fourth : RatFunc k := sec y + (sec z - sec y) * tau x y z

/-- The distinguished nonconstant mark of the pole frame. -/
def displaced (c : k) : RatFunc k :=
  RatFunc.C (1-c) * RatFunc.X / (RatFunc.X - RatFunc.C c)

/-- An arbitrary mark in the pole frame, including its constant line. -/
def poleLabel (c a b : k) : RatFunc k :=
  RatFunc.C a + RatFunc.C b / (RatFunc.X - RatFunc.C c)

/-- Three different slopes and a noncollinear triangle. -/
structure Good : Prop where
  xy : x.1 ≠ y.1
  xz : x.1 ≠ z.1
  zy : z.1 ≠ y.1
  off : offset x y z ≠ 0

variable {x y z}

theorem det_eq (h : z.1 ≠ y.1) :
    det x y z = ell y z * offset x y z := by
  have hu : ell y z ≠ 0 := sub_ne_zero.mpr h
  unfold offset ratio
  rw [mul_sub, ← mul_assoc, mul_div_cancel₀ _ hu]
  unfold det ell
  ring

theorem Good.of_det (a : x.1 ≠ y.1) (b : x.1 ≠ z.1) (e : z.1 ≠ y.1)
    (d : det x y z ≠ 0) : Good x y z :=
  ⟨a,b,e,right_ne_zero_of_mul ((det_eq e) ▸ d)⟩

theorem Good.det_ne (h : Good x y z) : det x y z ≠ 0 := by
  rw [det_eq h.zy]
  exact mul_ne_zero (sub_ne_zero.mpr h.zy) h.off

theorem Good.swap_right (h : Good x y z) : Good x z y := by
  apply of_det h.xz h.xy h.zy.symm
  rw [show det x z y = -det x y z by unfold det; ring]
  exact neg_ne_zero.mpr h.det_ne

theorem Good.swap_left (h : Good x y z) : Good y x z := by
  apply of_det h.xy.symm h.zy.symm h.xz.symm
  rw [show det y x z = -det x y z by unfold det; ring]
  exact neg_ne_zero.mpr h.det_ne

theorem Good.swap_ends (h : Good x y z) : Good z y x :=
  h.swap_left.swap_right.swap_left

theorem Good.ell_ne (h : Good x y z) : ell y z ≠ 0 := sub_ne_zero.mpr h.zy

theorem Good.ratio_ne (h : Good x y z) : ratio x y z ≠ 0 :=
  div_ne_zero (sub_ne_zero.mpr h.xy) h.ell_ne

theorem Good.ratio_mul (h : Good x y z) :
    ratio x y z * ell y z = x.1-y.1 :=
  div_mul_cancel₀ _ h.ell_ne

theorem Good.pole_mul (h : Good x y z) :
    pole x y z * ell y z = z.1-x.1 := by
  rw [pole,sub_mul,one_mul,h.ratio_mul,ell]
  ring

theorem Good.pole_ne (h : Good x y z) : pole x y z ≠ 0 :=
  left_ne_zero_of_mul (h.pole_mul.symm ▸ sub_ne_zero.mpr h.xz.symm)

theorem Good.pole_ne_one (h : Good x y z) : pole x y z ≠ 1 :=
  fun e => h.ratio_ne (sub_eq_self.mp e)

theorem Good.tauSlope_ne (h : Good x y z) : tauSlope x y z ≠ 0 :=
  div_ne_zero (mul_ne_zero h.pole_ne (sub_ne_zero.mpr h.xy)) h.off

theorem sec_ne (h : x.1 ≠ y.1) : sec x ≠ sec y := by
  intro e
  have n : RatFunc.C (x.1 - y.1) ≠ 0 := (map_ne_zero _).mpr (sub_ne_zero.mpr h)
  apply (variable_varies (k := k))
  refine ⟨(y.2-x.2)/(x.1-y.1),?_⟩
  rw [map_div₀,eq_div_iff n,map_sub,map_sub]
  unfold sec lin at e
  linear_combination e

theorem Good.sec_ne (h : Good x y z) :
    sec x ≠ sec y ∧ sec x ≠ sec z ∧ sec z ≠ sec y :=
  ⟨SecondChart.sec_ne h.xy,SecondChart.sec_ne h.xz,SecondChart.sec_ne h.zy⟩

theorem Good.linear_side (h : Good x y z) :
    sec z - sec y = RatFunc.C (ell y z) * (RatFunc.X - RatFunc.C (shift y z)) := by
  have e : ell y z * shift y z = y.2-z.2 := mul_div_cancel₀ _ h.ell_ne
  rw [mul_sub,← map_mul,e]
  simp only [sec,lin,ell,map_sub]
  ring

theorem Good.offset_eq (h : Good x y z) :
    RatFunc.C (offset x y z) =
      sec x - sec y - RatFunc.C (ratio x y z)*(sec z-sec y) := by
  have e := congrArg (RatFunc.C : k → RatFunc k) h.ratio_mul
  simp only [map_mul,ell,map_sub] at e
  simp only [offset,sec,lin,map_sub,map_mul]
  linear_combination RatFunc.X * e

theorem Good.tau_eq (_h : Good x y z) :
    tau x y z = RatFunc.C (pole x y z)*(sec x-sec y)/RatFunc.C (offset x y z) := by
  simp only [tau,lin,tauSlope,tauIntercept,sec,map_inv₀,map_mul,map_sub,div_eq_mul_inv]
  ring

theorem Good.pole_step (h : Good x y z) :
    tau x y z - RatFunc.C (pole x y z) =
    RatFunc.C (pole x y z * ratio x y z / offset x y z) * (sec z-sec y) := by
  rw [h.tau_eq,map_div₀,map_mul,div_mul_eq_mul_div]
  have nd : RatFunc.C (offset x y z) ≠ 0 := (map_ne_zero _).mpr h.off
  rw [sub_eq_iff_eq_add,div_eq_iff nd,add_mul,div_mul_cancel₀ _ nd]
  linear_combination -RatFunc.C (pole x y z) * h.offset_eq

theorem Good.fourth_eq (h : Good x y z) :
    fourth x y z = sec x - (sec y-sec x)*(sec z-sec x)/RatFunc.C (offset x y z) := by
  have nd : RatFunc.C (offset x y z) ≠ 0 := (map_ne_zero _).mpr h.off
  rw [fourth,h.tau_eq,← mul_div_assoc, pole,map_sub,map_one]
  field_simp
  linear_combination (sec y-sec x) * h.offset_eq

theorem Good.quartet (h : Good x y z) :
    (fourth x y z - sec y)*(sec z-sec x) =
      RatFunc.C (pole x y z)*(fourth x y z-sec x)*(sec z-sec y) := by
  have nd : RatFunc.C (offset x y z) ≠ 0 := (map_ne_zero _).mpr h.off
  rw [h.fourth_eq,pole,map_sub,map_one]
  field_simp
  linear_combination (sec x-sec y)*(sec z-sec x) * h.offset_eq

theorem Good.fourth_ne (h : Good x y z) : fourth x y z ≠ sec x := by
  have nd : RatFunc.C (offset x y z) ≠ 0 := (map_ne_zero _).mpr h.off
  rw [h.fourth_eq]
  exact fun e => div_ne_zero
    (mul_ne_zero (sub_ne_zero.mpr h.sec_ne.1.symm) (sub_ne_zero.mpr h.sec_ne.2.1.symm))
    nd (sub_eq_self.mp e)

theorem Good.inverse_fourth (h : Good x y z) :
    1 / (fourth x y z - sec x) =
      RatFunc.C (ratio x y z)/(sec y-sec x) + RatFunc.C (pole x y z)/(sec z-sec x) := by
  have n1 := sub_ne_zero.mpr h.sec_ne.1.symm
  have n2 := sub_ne_zero.mpr h.sec_ne.2.1.symm
  have n3 := sub_ne_zero.mpr h.fourth_ne
  have nd : RatFunc.C (offset x y z) ≠ 0 := (map_ne_zero _).mpr h.off
  rw [h.fourth_eq] at n3 ⊢
  rw [pole,map_sub,map_one]
  have h' : 1 / (sec x - (sec y-sec x)*(sec z-sec x)/RatFunc.C (offset x y z)-sec x)
      = -RatFunc.C (offset x y z) / ((sec y-sec x)*(sec z-sec x)) := by
    rw [div_eq_div_iff n3 (mul_ne_zero n1 n2)]
    field_simp
    ring
  rw [h']
  field_simp
  linear_combination -h.offset_eq

theorem Good.offset_swap_right (h : Good x y z) :
    offset x z y = offset x y z := by
  apply mul_left_cancel₀ h.swap_right.ell_ne
  rw [← det_eq h.swap_right.zy,show det x z y = -det x y z by unfold det; ring,det_eq h.zy]
  unfold ell
  ring

theorem Good.offset_swap_left (h : Good x y z) :
    offset y x z = -offset x y z / pole x y z := by
  rw [eq_div_iff h.pole_ne]
  apply mul_right_cancel₀ h.ell_ne
  rw [mul_assoc,h.pole_mul,← ell,mul_comm (offset y x z),← det_eq h.swap_left.zy,
    neg_mul,mul_comm (offset x y z),← det_eq h.zy]
  unfold det
  ring

theorem Good.fourth_swap_right (h : Good x y z) :
    fourth x z y = fourth x y z := by
  rw [h.swap_right.fourth_eq,h.fourth_eq,h.offset_swap_right,mul_comm]

theorem Good.fourth_swap_left (h : Good x y z) :
    fourth y x z = fourth x y z := by
  rw [h.swap_left.fourth_eq,h.offset_swap_left,map_div₀,map_neg,fourth,h.tau_eq]
  have nd : RatFunc.C (offset x y z) ≠ 0 := (map_ne_zero _).mpr h.off
  have nc : RatFunc.C (pole x y z) ≠ 0 := (map_ne_zero _).mpr h.pole_ne
  field_simp
  ring

theorem Good.fourth_swap_ends (h : Good x y z) :
    fourth z y x = fourth x y z :=
  h.swap_left.swap_right.fourth_swap_left.trans
    (h.swap_left.fourth_swap_right.trans h.fourth_swap_left)

theorem Good.fourth_diff (h : Good x y z) :
    fourth x y z ≠ sec x ∧ fourth x y z ≠ sec y ∧ fourth x y z ≠ sec z :=
  ⟨h.fourth_ne, h.fourth_swap_left ▸ h.swap_left.fourth_ne,
    h.fourth_swap_ends ▸ h.swap_ends.fourth_ne⟩

#print axioms Good.pole_mul
#print axioms Good.quartet
#print axioms Good.inverse_fourth
#print axioms Good.fourth_swap_right
#print axioms Good.fourth_swap_left
#print axioms Good.fourth_swap_ends
#print axioms Good.fourth_diff

end ConcreteF.SecondChart
