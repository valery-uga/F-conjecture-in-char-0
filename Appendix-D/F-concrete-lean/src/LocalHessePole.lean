import LocalHesseLift
import FRDrawChart
import FRDrawPole
import ChartDefs

/-!
# Admissible triangles, pole parameters, and their reductions

All three slope differences, the affine determinant and the intercept
offset are units after reduction. This gives the ordinary Good predicate
in the coefficient field and the required unit tests for both frames.
-/
open scoped Classical Matrix
open RationalSections.Rooted RationalSections.LabelHeight
open RationalSections.Blocks.IntegralHesse (general)
open ConcreteF.SecondChart
noncomputable section
namespace ConcreteF.Final

variable {O K R : Type*} [CommRing O] [Field K] [CommRing R]
variable {i j l : Hesse}

theorem drawLabels_sec (ζ : K) (M : Mat3 K) (i : Hesse) :
    drawLabels ζ M i = sec (drawPt ζ M i) := by
  simp only [drawLabels, polynomials, affine, liftP, sec, lin, map_add, map_mul,
    RatFunc.algebraMap_X, RatFunc.algebraMap_C]

theorem det_eq_det2 (x y z : Pt K) :
    SecondChart.det x y z = det2 (y-x) (z-x) := by
  simp only [SecondChart.det,det2,Prod.fst_sub,Prod.snd_sub]
  ring

/-- Every ordered noncollinear triple on a retained field draw is
admissible for the change to the second plane. -/
theorem draw_good {ζ : K} {M : Mat3 K} (hζ : ζ^2+ζ+1=0) (h : retained ζ M)
    (g : general i j l) :
    Good (drawPt ζ M i) (drawPt ζ M j) (drawPt ζ M l) := by
  apply Good.of_det ((draw_injective h).ne g.1) ((draw_injective h).ne g.2.1)
    ((draw_injective h).ne g.2.2.1.symm)
  rw [det_eq_det2]
  exact (draw_basis hζ h g).ne_zero

theorem draw_pole_units {ζ : R} {M : Mat3 R} (h : retained ζ M) (g : general i j l) :
    let q := poleAt (drawPt ζ M i) (drawPt ζ M j) (drawPt ζ M l)
    IsUnit q ∧ IsUnit (q-1) :=
  poleAt_units (h.2.2 _ _ g.1.symm) (h.2.2 _ _ g.2.1.symm) (h.2.2 _ _ g.2.2.1)

namespace QuotientLift
variable {L : QuotientLift O K R} {ζ : O} {M : Mat3 O}
variable {x y z : Pt K} {p q r : Pt R}

theorem ReducesPt.sub (hx : L.ReducesPt x p) (hy : L.ReducesPt y q) :
    L.ReducesPt (x-y) (p-q) :=
  ⟨hx.1.sub hy.1,hx.2.sub hy.2⟩

theorem ReducesPt.det2 (hx : L.ReducesPt x p) (hy : L.ReducesPt y q) :
    L.Reduces (Final.det2 x y) (Final.det2 p q) :=
  (hx.1.mul hy.2).sub (hx.2.mul hy.1)

theorem ReducesPt.det (hx : L.ReducesPt x p) (hy : L.ReducesPt y q)
    (hz : L.ReducesPt z r) :
    L.Reduces (SecondChart.det x y z) (Final.det2 (q-p) (r-p)) := by
  rw [det_eq_det2]
  exact (hy.sub hx).det2 (hz.sub hx)

variable [Nontrivial R]

theorem ReducesPt.shift (hy : L.ReducesPt y q) (hz : L.ReducesPt z r)
    (u : IsUnit (r.1-q.1)) :
    L.Reduces (SecondChart.shift y z) ((q.2-r.2) * Ring.inverse (r.1-q.1)) :=
  (hy.2.sub hz.2).div (hz.1.sub hy.1) u

theorem ReducesPt.pole (hx : L.ReducesPt x p) (hy : L.ReducesPt y q)
    (hz : L.ReducesPt z r) (u : IsUnit (r.1-q.1)) :
    L.Reduces (SecondChart.pole x y z) (poleAt p q r) :=
  L.reduces_one.sub ((hx.1.sub hy.1).div (hz.1.sub hy.1) u)

theorem ReducesPt.offset (hx : L.ReducesPt x p) (hy : L.ReducesPt y q)
    (hz : L.ReducesPt z r) (u : IsUnit (r.1-q.1)) :
    L.Reduces (SecondChart.offset x y z) (Final.det2 (q-p) (r-p) * Ring.inverse (r.1-q.1)) := by
  have neq := sub_ne_zero.mp ((hz.1.sub hy.1).ne_zero u.ne_zero)
  have eq : SecondChart.offset x y z = SecondChart.det x y z / ell y z := by
    rw [SecondChart.det_eq neq]
    exact (mul_div_cancel_left₀ _ (sub_ne_zero.mpr neq)).symm
  rw [eq]
  exact (hx.det hy hz).div (hz.1.sub hy.1) u

theorem lifted_good (hζ : (L.emb ζ)^2+L.emb ζ+1=0)
    (h : retained (L.red ζ) (L.red.mapMatrix M)) (g : general i j l) :
    let X := drawPt (L.emb ζ) (L.emb.mapMatrix M)
    Good (X i) (X j) (X l) :=
  draw_good hζ (retained_of_reduction h) g

theorem reduces_pole (h : retained (L.red ζ) (L.red.mapMatrix M))
    (g : general i j l) :
    let X := drawPt (L.emb ζ) (L.emb.mapMatrix M)
    let Y := drawPt (L.red ζ) (L.red.mapMatrix M)
    L.Reduces (pole (X i) (X j) (X l)) (poleAt (Y i) (Y j) (Y l)) :=
  (reduces_draw h i).pole (reduces_draw h j) (reduces_draw h l) (h.2.2 _ _ g.2.2.1)

/-- The quantities used to construct the two nets of Section 7 have
well-defined images in the finite ring. The scalar factors are units. -/
theorem reduces_frame (hζ : (L.red ζ)^2+L.red ζ+1=0)
    (h : retained (L.red ζ) (L.red.mapMatrix M)) (g : general i j l) :
    let X := drawPt (L.emb ζ) (L.emb.mapMatrix M)
    let x := X i
    let y := X j
    let z := X l
    (∃ a : R, L.Reduces (ell y z) a ∧ IsUnit a) ∧
      (∃ b : R, L.Reduces (shift y z) b) ∧
      (∃ d : R, L.Reduces (offset x y z) d ∧ IsUnit d) ∧
      (∃ u : R, L.Reduces (tauSlope x y z) u ∧ IsUnit u) ∧
      (∃ v : R, L.Reduces (tauIntercept x y z) v) := by
  have hx := reduces_draw h i
  have hy := reduces_draw h j
  have hz := reduces_draw h l
  have zy := h.2.2 _ _ g.2.2.1
  have rp := reduces_pole h g
  have pu := (draw_pole_units h g).1
  have rd := hx.offset hy hz zy
  have detu : IsUnit _ := draw_basis hζ h g
  have du := detu.mul zy.ringInverse
  exact ⟨⟨_,hz.1.sub hy.1,zy⟩, ⟨_,hy.shift hz zy⟩, ⟨_,rd,du⟩,
    ⟨_,(rp.mul (hx.1.sub hy.1)).div rd du,
       (pu.mul (h.2.2 _ _ g.1.symm)).mul du.ringInverse⟩,
    ⟨_,(rp.mul (hx.2.sub hy.2)).div rd du⟩⟩

end QuotientLift
#print axioms draw_good
#print axioms QuotientLift.lifted_good
#print axioms QuotientLift.reduces_pole
#print axioms QuotientLift.reduces_frame
end ConcreteF.Final
