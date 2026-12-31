import LinearCenter

/-!
# A bounded chart and a contraction center for every actual pole pair

This specializes the horizontal side reduction to the triangles used
in the finite period tests. It keeps the product and the translation
direction in the original coordinates.
-/
open scoped Classical
open RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.Motions ConcreteF.Windows
open ConcreteF.Oblique (act)
open RatFunc (C X)
noncomputable section
namespace ConcreteF.LinearChild
set_option maxHeartbeats 1000000
set_option maxRecDepth 4400
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

structure Axis (m : Posn Ground) (n : ℕ) : Prop where
  short : small omegaK n m
  tangent : m X-m 0 ∈ opSet omegaK n
  linear : isSection (m X-m 0)
  scale : ∃ c : Ground, C c ∈ opSet omegaK n ∧ Signed.Scales Signed.moveConst (act m c)

variable {u x n p D : ℕ} {d : PolePair Ground}

theorem chart_for (h : d.Regular) (hd : d.Bounded omegaK u) (j : Bool) (price : u+16 ≤ x) :
    ∃ m : Posn Ground, Axis m x ∧ m 0 = C (d.center j) ∧ m 1-m 0 = d.u j ∧
      m X-m 0 = d.w j := by
  obtain ⟨nz,_,linw,k,nk,eq⟩ := h.horizontal j
  let s := Units.mk0 k nk
  let v := Units.mk0 (d.u j) nz
  let b := -k*d.c
  let t := d.z-d.r*d.z-d.center j
  let m := motion s b v (C (d.center j))
  have q : d.w j / d.u j = lin k b := by
    rw [eq,lin,show b = -k*d.c from rfl,map_mul,map_neg]
    ring
  have dep : lin k b ∈ opSet omegaK (u+8) := by
    rw [← q]
    exact opSet_div (opSet_mono _ (by omega) (hd.tangent _)) (hd.direction _)
  obtain ⟨ds,db⟩ := Row.lin_depth dep
  have hm : small omegaK x m :=
    small_motion (opSet_mono _ (by omega) ds) (opSet_mono _ (by omega) db)
      (opSet_mono _ (by omega) (hd.direction _)) (opSet_mono _ (by omega) (hd.p _))
  have w : v.val * sub s b X = d.w j := by
    rw [sub_var]
    change d.u j * lin k b = _
    rw [←q,mul_div_cancel₀ _ nz]
  have linEq : d.w j = lin d.r t := by
    simp only [PolePair.w,PolePair.x,lin,t,map_sub,map_mul]
    ring
  have zero : m 0 = C (d.center j) := by simp [m,motion_apply]
  have one : m 1-m 0 = d.u j := by
    change motion s b v (C (d.center j)) 1 - m 0 = _
    rw [zero,motion_apply,map_one,mul_one,add_sub_cancel_left]
    rfl
  have var : m X-m 0 = d.w j := by
    change motion s b v (C (d.center j)) X - m 0 = _
    rw [zero,motion_apply,add_sub_cancel_left,w]
  refine ⟨m,⟨hm,?_,var.symm ▸ linw,root s b d.r t,?_,contract h.slope (w.trans linEq)⟩,zero,one,var⟩
  · rw [var]
    exact opSet_mono _ (by omega) (hd.tangent _)
  have ts := (Row.lin_depth (linEq ▸ hd.tangent j)).2
  rw [root,map_sub,map_div₀,map_mul C s.val t]
  exact opSet_mono _ price (opSet_sub (opSet_mono _ (by omega : u+8+5 ≤ u+15) db)
    (opSet_div (opSet_mul ds (opSet_mono _ (by omega) ts)) (opSet_mono _ (by omega) hd.r)))

#print axioms chart_for
end ConcreteF.LinearChild
