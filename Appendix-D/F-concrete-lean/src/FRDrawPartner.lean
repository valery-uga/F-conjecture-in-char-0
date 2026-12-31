import FRDrawChart

/-!
# The fourth point on a line

For an ordered noncollinear triple i,j,k, let m be the third point of
the line through i and j. In the coordinates x,y,z,r,s,t of the matrix,
m lies at x+β(y-x). Replacing s by β is injective on retained matrices.
This keeps the relevant sample space the same size, including all scales.
-/
open scoped Classical Matrix
open RationalSections.Rooted RationalSections.Blocks.IntegralHesse
noncomputable section
namespace ConcreteF.Final.Chart
variable {R : Type*} [CommRing R] {ζ : R}

def ratio (a b r s : R) : R := Ring.inverse (a*r + b*s) * (b*s)

theorem ratio_cancel (a b r s : R) (u : IsUnit (a*r + b*s)) :
    (a*r + b*s) * ratio a b r s = b*s := by
  rw [ratio, ← mul_assoc, Ring.mul_inverse_cancel _ u, one_mul]

theorem ratio_inj {a b r s t : R} (ha : IsUnit a) (hb : IsUnit b) (hr : IsUnit r)
    (us : IsUnit (a*r + b*s)) (ut : IsUnit (a*r + b*t))
    (e : ratio a b r s = ratio a b r t) : s = t := by
  have cross : (a*r+b*t)*(b*s) = (a*r+b*s)*(b*t) := by
    calc
      _ = (a*r+b*t)*((a*r+b*s)*ratio a b r s) := by rw [ratio_cancel _ _ _ _ us]
      _ = _ := by rw [mul_left_comm, e, ratio_cancel _ _ _ _ ut]
  apply hb.mul_left_cancel
  apply (ha.mul hr).mul_left_cancel
  linear_combination cross

theorem ratio_affine {a b c r s t : R} {x y z : R} (ht : IsUnit (c*t))
    (e : a*r + b*s = c*t) (f : a*(r*x) + b*(s*y) = c*(t*z)) :
    z = x + ratio a b r s * (y-x) := by
  have u : IsUnit (a*r+b*s) := e.symm ▸ ht
  apply u.mul_left_cancel
  rw [mul_add, ← mul_assoc _ _ (y-x), ratio_cancel _ _ _ _ u]
  linear_combination -(f) + z*e

theorem partner_affine {a b c : R} {u v w : Vec3 R}
    (hc : IsUnit c) (hu : IsUnit (u 2)) (hv : IsUnit (v 2)) (hw : IsUnit (w 2))
    (rel : a • u + b • v = c • w) :
    IsUnit (a*u 2 + b*v 2) ∧
    normPt w = linePt (normPt u) (normPt v - normPt u) (ratio a b (u 2) (v 2)) := by
  have d : a*u 2 + b*v 2 = c*w 2 := congrFun rel 2
  have coord (i : Fin 3) :
      a * rawCol (normPt u) (u 2) i + b * rawCol (normPt v) (v 2) i =
        c * rawCol (normPt w) (w 2) i := by
    rw [rawCol_normPt hu, rawCol_normPt hv, rawCol_normPt hw]
    exact congrFun rel i
  refine ⟨d.symm ▸ hc.mul hw, ?_⟩
  apply Prod.ext
  · change (normPt w).1 =
      (normPt u).1 + ratio a b (u 2) (v 2) * ((normPt v).1 - (normPt u).1)
    exact ratio_affine (hc.mul hw) d (coord 0)
  · change (normPt w).2 =
      (normPt u).2 + ratio a b (u 2) (v 2) * ((normPt v).2 - (normPt u).2)
    exact ratio_affine (hc.mul hw) d (coord 1)

def partnerCoords (ζ : R) (i j k : Hesse) (a b : R) (M : Mat3 R) : Data R :=
  let r := (M *ᵥ hcol ζ i) 2
  let s := (M *ᵥ hcol ζ j) 2
  let t := (M *ᵥ hcol ζ k) 2
  (drawPt ζ M i, drawPt ζ M j, drawPt ζ M k, ratio a b r s, r, t)

/-- The two fixed coefficients a and b depend only on the ordered triple and
its partner, never on the sampled matrix. -/
theorem partner_sampling (hz : ζ^2 + ζ + 1 = 0) {i j k m : Hesse}
    (g : general i j k) (im : i ≠ m) (jm : j ≠ m) (bad : ¬general i j m) :
    ∃ a b : R, Function.Injective (fun M : DrawMatrices ζ => partnerCoords ζ i j k a b M.val) ∧
      ∀ M : DrawMatrices ζ, drawPt ζ M.val m =
        linePt (drawPt ζ M.val i) (drawPt ζ M.val j - drawPt ζ M.val i)
          (ratio a b ((M.val *ᵥ hcol ζ i) 2) ((M.val *ᵥ hcol ζ j) 2)) := by
  obtain ⟨a,b,c,ha,hb,hc,rel⟩ := partner_columns hz g im jm bad
  have hit (M : DrawMatrices ζ) :
      IsUnit (a*((M.val *ᵥ hcol ζ i) 2) + b*((M.val *ᵥ hcol ζ j) 2)) ∧
      drawPt ζ M.val m =
        linePt (drawPt ζ M.val i) (drawPt ζ M.val j - drawPt ζ M.val i)
          (ratio a b ((M.val *ᵥ hcol ζ i) 2) ((M.val *ᵥ hcol ζ j) 2)) := by
    apply partner_affine hc (M.property.2.1 i) (M.property.2.1 j) (M.property.2.1 m)
    rw [← Matrix.mulVec_smul, ← Matrix.mulVec_smul, ← Matrix.mulVec_smul,
      ← Matrix.mulVec_add, rel]
  refine ⟨a,b,?_,fun M => (hit M).2⟩
  intro M N eq
  simp only [partnerCoords, Prod.mk.injEq] at eq
  obtain ⟨x,y,z,e,r,t⟩ := eq
  rw [← r] at e
  have un := (hit N).1
  rw [← r] at un
  have s := ratio_inj ha hb (M.property.2.1 i) (hit M).1 un e
  apply Subtype.ext
  apply coords_inj hz g
  rw [coords_of_retained i j k M.property, coords_of_retained i j k N.property,
    x, y, z, r, s, t]

#print axioms partner_sampling
end ConcreteF.Final.Chart
