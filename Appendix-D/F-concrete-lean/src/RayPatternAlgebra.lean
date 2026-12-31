import LocalEightArrayLines

/-! The change of coordinates in Note D §5. -/
open scoped Classical
open RationalSections RationalSections.LabelHeight RationalSections.Compactness
noncomputable section
namespace ConcreteF.RayPattern
variable {k : Type*} [Field k]

def axis (c : k) : RatFunc k := RatFunc.X - RatFunc.C c
def dir (c i : k) : RatFunc k := 1 + RatFunc.C i * axis c
def point (h c x : k) := RatFunc.C (h*x) * axis c
def step (h c i r : k) := RatFunc.C (h/r) * dir c i
def phi (i r r' z : k) := i*(r'-(r'-r)*z)/(r*r')
def target (h c i r r' z : k) := RatFunc.C (h*((r'-(r'-r)*z)/(r*r'))) * dir c i
def interp (x y z : k) := x+(y-x)*z

theorem axis_section (c : k) : isSection (axis c) :=
  ⟨1,-c, by simp [axis,lin,sub_eq_add_neg]⟩

theorem dir_section (c i : k) : isSection (dir c i) :=
  isSection.add (show isSection (1 : RatFunc k) from ⟨0,1,by simp [lin]⟩)
    ((axis_section c).scale i)

theorem axis_free (c u : k) : axis c ≠ RatFunc.C u := by
  intro h
  exact variable_varies ⟨u+c,by rw [map_add, ← h,axis,sub_add_cancel]⟩

theorem scaled_indep (c i : k) {a b : k} (ha : a ≠ 0) (hb : b ≠ 0) :
    independent (RatFunc.C a * axis c) (RatFunc.C b * dir c i) := by
  refine ⟨mul_ne_zero ((map_ne_zero _).mpr ha)
    (by simpa using axis_free c 0), ?_⟩
  intro u e
  unfold dir at e
  have q : RatFunc.C (u*a-b*i) * axis c = RatFunc.C b := by
    rw [map_sub,map_mul,map_mul]
    linear_combination -e
  have z : RatFunc.C (u*a-b*i) ≠ 0 := by
    intro f
    rw [f,zero_mul] at q
    exact ((map_ne_zero _).mpr hb) q.symm
  apply axis_free c (b/(u*a-b*i))
  rw [map_div₀,eq_div_iff z,mul_comm,q]

theorem step_to_point (h c : k) {i : k} (hi : i ≠ 0) (r : k) :
    step h c i r = point h (c-1/i) (i/r) := by
  have hi' : RatFunc.C i ≠ 0 := (map_ne_zero _).mpr hi
  unfold step point dir axis
  simp only [map_mul,map_sub,map_div₀,map_one]
  by_cases hr : r = 0
  · simp [hr]
  have hr' : RatFunc.C r ≠ 0 := (map_ne_zero _).mpr hr
  field_simp
  ring

theorem target_to_point (h c : k) {i : k} (hi : i ≠ 0) (r r' z : k) :
    target h c i r r' z = point h (c-1/i) (phi i r r' z) := by
  have hi' : RatFunc.C i ≠ 0 := (map_ne_zero _).mpr hi
  let u := (r'-(r'-r)*z)/(r*r')
  have g : phi i r r' z = i*u := (mul_div_assoc _ _ _).symm.symm
  rw [g]
  change RatFunc.C (h*u)*dir c i = _
  unfold point dir axis
  rw [map_mul,map_mul,map_mul,map_sub,map_div₀ RatFunc.C 1 i,map_one]
  field_simp
  ring

structure Data (h a p q r r' s : k) : Prop where
  hn : h ≠ 0
  an : a ≠ 0
  pn : p ≠ 0
  qn : q ≠ 0
  rn : r ≠ 0
  rn' : r' ≠ 0
  sn : s ≠ 0
  rr : r ≠ r'
  left : s = r+a*p
  right : s = r'+a*q

variable {h a p q r r' s : k}

def U (h c a p q s : k) := RatFunc.C (h*s/(a*p*q)) * axis c
def W (h c i r r' s : k) := RatFunc.C (h*s/(r*r')) * dir c i
def coef (a p s : k) := a*p/s

namespace Data
variable (A : Data h a p q r r' s)
include A

theorem indep (c i : k) : independent (U h c a p q s) (W h c i r r' s) :=
  scaled_indep c i (div_ne_zero (mul_ne_zero A.hn A.sn)
    (mul_ne_zero (mul_ne_zero A.an A.pn) A.qn))
    (div_ne_zero (mul_ne_zero A.hn A.sn) (mul_ne_zero A.rn A.rn'))

theorem params : coef a q s ≠ 0 ∧ coef a q s ≠ 1 ∧ coef a p s ≠ 0 ∧
    coef a p s ≠ 1 ∧ coef a q s ≠ coef a p s := by
  unfold coef
  refine ⟨div_ne_zero (mul_ne_zero A.an A.qn) A.sn, ?_,
    div_ne_zero (mul_ne_zero A.an A.pn) A.sn, ?_, ?_⟩
  · rw [Ne,div_eq_iff A.sn,one_mul]
    intro e
    exact A.rn' (by linear_combination -A.right - e)
  · rw [Ne,div_eq_iff A.sn,one_mul]
    intro e
    exact A.rn (by linear_combination -A.left - e)
  · intro e
    have eq := (div_left_inj' A.sn).mp e
    exact A.rr (by linear_combination A.right - A.left + eq)

theorem u_eq (c : k) :
    RatFunc.C (coef a q s) * U h c a p q s = point h c (1/p) ∧
    RatFunc.C (coef a p s) * U h c a p q s = point h c (1/q) := by
  have h1 : a*q/s * (h*s/(a*p*q)) = h*(1/p) := by
    field_simp [A.an,A.pn,A.qn,A.sn]
  have h2 : a*p/s * (h*s/(a*p*q)) = h*(1/q) := by
    field_simp [A.an,A.pn,A.qn,A.sn]
  simp only [U,point,coef,← mul_assoc,← map_mul,h1,h2,and_self]

theorem w_eq (c i : k) :
    (1-RatFunc.C (coef a q s)) * W h c i r r' s = step h c i r ∧
    (1-RatFunc.C (coef a p s)) * W h c i r r' s = step h c i r' := by
  have h1 : (1-a*q/s)*(h*s/(r*r')) = h/r := by
    field_simp [A.rn,A.rn',A.sn]
    rw [A.right]
    ring
  have h2 : (1-a*p/s)*(h*s/(r*r')) = h/r' := by
    field_simp [A.rn,A.rn',A.sn]
    rw [A.left]
    ring
  simp only [W,step,coef,← mul_assoc,← map_one RatFunc.C,← map_sub,← map_mul,h1,h2,and_self]

end Data
end ConcreteF.RayPattern
