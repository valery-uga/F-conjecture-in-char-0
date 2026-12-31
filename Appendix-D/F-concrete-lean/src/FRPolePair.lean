import ChartPlanes
import ChartColor
import FRPoleCandidate

/-!
# The two-point comparison on the pole plane

The variable point x lies on an affine line. Its partner x' is in the
pole plane, with a nonzero residue. The common quartet is written with
the two constant endpoints first. Either endpoint can be the center
of a horizontal triangle.
-/

open scoped Classical
open RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.SecondChart ConcreteF.Final.PoleData
open RatFunc (C X)
noncomputable section
namespace ConcreteF

structure PolePair (k : Type*) [Field k] where
  z : k
  y : k
  c : k
  r : k

namespace PolePair
variable {k : Type*} [Field k] (D : PolePair k)

def lam := D.y-D.z-(D.c-D.z)*D.r
def x : RatFunc k := C D.z + C D.r * (X-C D.z)
def aux : RatFunc k := C D.z + C D.lam * (X-C D.z) / (X-C D.c)

def center (i : Bool) := if i then D.y else D.z

def u (i : Bool) := D.aux - C (D.center i)
def w (i : Bool) := D.x - C (D.center i)
def ray (i : Bool) (s : k) := C (D.center i) + C s * D.u i

structure Regular : Prop where
  denom : D.c-D.z ≠ 0
  beta : (D.c-D.z)*D.r ≠ 0
  other : (D.c-D.z)*D.r ≠ D.y-D.z

def Listed (S : Finset (RatFunc k)) :=
  C D.z ∈ S ∧ C D.y ∈ S ∧ D.x ∈ S ∧ D.aux ∈ S

theorem x_section : isSection D.x := by
  refine ⟨D.r,D.z-D.r*D.z,?_⟩
  rw [lin,map_sub,map_mul,x]
  ring

theorem x_minus (i : Bool) : isSection (D.w i) := by
  refine ⟨D.r,D.z-D.r*D.z-D.center i,?_⟩
  simp only [w,x,lin,map_sub,map_mul]
  ring

theorem X_nonzero (c : k) : (X : RatFunc k) - C c ≠ 0 :=
  sub_ne_zero.mpr fun e => variable_varies ⟨c,e⟩

theorem aux_expr : D.aux = poleLabel D.c (D.z + D.lam) (D.lam*(D.c-D.z)) := by
  have nc := X_nonzero D.c
  rw [aux,poleLabel,map_add,map_mul,map_sub]
  field_simp
  ring

theorem ray_expr (i : Bool) (s : k) : D.ray i s =
    poleLabel D.c (D.center i + s*(D.z+D.lam-D.center i)) (s*(D.lam*(D.c-D.z))) := by
  simp only [ray,u,aux_expr,poleLabel,map_add,map_mul,map_sub]
  ring

theorem aux_in : InPole D.c D.aux := ⟨_,_,D.aux_expr⟩

theorem ray_in (i : Bool) (s : k) : InPole D.c (D.ray i s) := ⟨_,_,D.ray_expr i s⟩

variable {D}
namespace Regular
variable (h : D.Regular)
include h

theorem slope : D.r ≠ 0 := right_ne_zero_of_mul h.beta

theorem lam_ne : D.lam ≠ 0 := sub_ne_zero.mpr h.other.symm

theorem aux_varies : Varies D.aux := by
  rw [D.aux_expr,poleLabel_varies]
  exact mul_ne_zero h.lam_ne h.denom

theorem ray_varies (i : Bool) {s : k} (hs : s ≠ 0) : Varies (D.ray i s) := by
  rw [D.ray_expr,poleLabel_varies]
  exact mul_ne_zero hs (mul_ne_zero h.lam_ne h.denom)

theorem u_ne (i : Bool) : D.u i ≠ 0 :=
  sub_ne_zero.mpr fun e => h.aux_varies ⟨_,e⟩

theorem x_varies : Varies D.x := by
  rintro ⟨b,e⟩
  apply variable_varies (k := k)
  refine ⟨D.z+(b-D.z)/D.r,?_⟩
  have r : C D.r ≠ 0 := (map_ne_zero _).mpr h.slope
  rw [map_add,map_div₀,map_sub]
  unfold x at e
  field_simp
  linear_combination e

theorem w_ne (i : Bool) : D.w i ≠ 0 :=
  sub_ne_zero.mpr fun e => h.x_varies ⟨_,e⟩

/-- This is the constant quartet used to force one of the two
horizontal test triangles. -/
theorem quartet : (D.aux - C D.z)*(D.x - C D.y) =
    C (-D.lam/((D.c-D.z)*D.r))*(D.aux-C D.y)*(D.x-C D.z) := by
  have nc := X_nonzero D.c
  have hd : C D.c-C D.z ≠ 0 := by rw [← map_sub]; exact (map_ne_zero _).mpr h.denom
  have hr : C D.r ≠ 0 := (map_ne_zero _).mpr h.slope
  simp only [x,aux,lam,map_div₀,map_neg,map_sub,map_mul]
  field_simp
  ring

/-- The horizontal hypothesis in Note M §5. -/
theorem horizontal (i : Bool) : D.u i ≠ 0 ∧ D.w i ≠ 0 ∧ isSection (D.w i) ∧
    ∃ κ : k, κ ≠ 0 ∧ D.w i / D.u i = C κ * (X - C D.c) := by
  refine ⟨h.u_ne i,h.w_ne i,D.x_minus i,?_⟩
  have nc := X_nonzero D.c
  cases i with
  | false =>
    refine ⟨D.r / D.lam,div_ne_zero h.slope h.lam_ne,?_⟩
    have hl : C D.lam ≠ 0 := (map_ne_zero _).mpr h.lam_ne
    rw [div_eq_iff (h.u_ne false)]
    simp only [w,u,center,if_false,Bool.false_eq_true,x,aux,map_div₀]
    field_simp
    ring
  | true =>
    refine ⟨-1 / (D.c-D.z),div_ne_zero (by simp) h.denom,?_⟩
    have hd : C D.c-C D.z ≠ 0 := by rw [← map_sub]; exact (map_ne_zero _).mpr h.denom
    rw [div_eq_iff (h.u_ne true)]
    simp only [w,u,center,if_true,x,aux,lam,map_div₀,map_neg,map_one,map_sub,map_mul]
    field_simp
    ring

end Regular

/-- Both comparison rows use the same auxiliary point. -/
def first (z : Bool) (c r : k) : PolePair k :=
  ⟨endpoint k z,1-endpoint k z,c,r⟩

def second (z : Bool) (c y r : k) : PolePair k :=
  ⟨endpoint k z,y,c,r+increment z c y⟩

theorem shifted {z : Bool} {c y r : k} (ne : c - endpoint k z ≠ 0) :
    (c - endpoint k z)*(second z c y r).r =
      (c - endpoint k z)*r + y - (1-endpoint k z) := by
  rw [second,increment]
  dsimp
  rw [mul_add,mul_div_cancel₀ _ ne]
  ring

theorem common_aux {z : Bool} {c y r : k} (ne : c - endpoint k z ≠ 0) :
    (first z c r).aux = (second z c y r).aux := by
  have l : (first z c r).lam = (second z c y r).lam := by
    rw [lam,lam]
    change 1-endpoint k z-endpoint k z-(c-endpoint k z)*r =
      y-endpoint k z-(c-endpoint k z)*(second z c y r).r
    rw [shifted ne]
    ring
  rw [aux,aux,l]
  rfl

theorem regular_pair {z : Bool} {c y r : k} (ne : c - endpoint k z ≠ 0)
    (h : regularBeta c (endpoint k z) y r) :
    (first z c r).Regular ∧ (second z c y r).Regular := by
  refine ⟨⟨ne,h.1,h.2.1⟩,ne,?_,?_⟩
  · change (c-endpoint k z)*(second z c y r).r ≠ 0
    rw [shifted ne]
    exact h.2.2.1
  change (c-endpoint k z)*(second z c y r).r ≠ y-endpoint k z
  rw [shifted ne]
  exact h.2.2.2

#print axioms Regular.horizontal
#print axioms Regular.quartet
#print axioms common_aux
#print axioms regular_pair
end PolePair
end ConcreteF
