import LocalHesseChart
import FRDrawDefs

/-!
# Hesse configurations defined using the integral columns of (7.1)

Writing the inverse change of homogeneous coordinates explicitly recovers
the chart required for the nine-point argument. In particular the conclusion
applies to every retained matrix lifted to the number field.
-/
open Set MeasureTheory
open scoped Classical Matrix ENNReal
open RationalSections.Rooted RationalSections.LabelHeight
open RationalSections.Blocks.IntegralHesse (col)
noncomputable section
namespace ConcreteF.Final

variable {K : Type*} [Field K] {z : K} {M : Mat3 K}

/-- Undo the transformation to the three integral coordinates. -/
def undoHesse (z : K) (x : Vec3 K) : Col K :=
  (x 0,x 1,(1-z)*x 2-x 0-x 1)

theorem undo_hcol (hz : z^3 = 1) (ne : z ≠ 1) (i : Hesse) :
    undoHesse z (hcol z i) = column z i := by
  have h := Nine.quadratic hz ne
  have coord (a b c : K) : ![a,b,c] 2 = c := rfl
  obtain ⟨g,j⟩ := i
  fin_cases g <;> fin_cases j <;> ext <;>
    norm_num [undoHesse,hcol,column,cubics,col,evalPair,coord] <;>
    first | ring1 | linear_combination h | linear_combination -h

def undoDraw (z : K) (M : Mat3 K) (x : Vec3 K) : Col K :=
  undoHesse z (M⁻¹ *ᵥ x)

theorem undoDraw_add (z : K) (M : Mat3 K) (x y : Vec3 K) :
    undoDraw z M (x + y) = undoDraw z M x + undoDraw z M y := by
  unfold undoDraw undoHesse
  rw [Matrix.mulVec_add]
  ext <;> simp
  ring

theorem undoDraw_smul (z : K) (M : Mat3 K) (s : K) (x : Vec3 K) :
    undoDraw z M (s • x) = s • undoDraw z M x := by
  unfold undoDraw undoHesse
  rw [Matrix.mulVec_smul]
  ext <;> simp
  ring

theorem undo_mulVec (hz : z^3 = 1) (ne : z ≠ 1) (hd : IsUnit M.det)
    (i : Hesse) : undoDraw z M (M *ᵥ hcol z i) = column z i := by
  rw [undoDraw, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hd,
    Matrix.one_mulVec, undo_hcol hz ne]

theorem normalize_combo (x : Vec3 K) (hx : IsUnit (x 2)) :
    x = x 2 • ((normPt x).1 • ![1,0,0] + (normPt x).2 • ![0,1,0] + ![0,0,1]) := by
  ext i
  fin_cases i <;>
    simp [normPt, ← mul_assoc, mul_inv_cancel₀ hx.ne_zero]

/-- A retained matrix gives an affine chart on the original Hesse columns. -/
theorem draw_chart (hz : z^3 = 1) (ne : z ≠ 1) (hm : retained z M) :
    chart (column z) (fun i => (drawPt z M i).1) (fun i => (drawPt z M i).2) := by
  refine ⟨undoDraw z M ![1,0,0], undoDraw z M ![0,1,0], undoDraw z M ![0,0,1], ?_⟩
  intro i
  refine ⟨_, (hm.2.1 i).ne_zero, ?_⟩
  rw [← undo_mulVec hz ne hm.1]
  have eq := congrArg (undoDraw z M) (normalize_combo _ (hm.2.1 i))
  simp only [undoDraw_smul, undoDraw_add] at eq
  exact eq

theorem draw_injective (hm : retained z M) :
    Function.Injective (fun i => (drawPt z M i).1) := by
  intro i j h
  by_contra ne
  exact (hm.2.2 i j ne).ne_zero (sub_eq_zero.mpr h.symm)

/-- The section with slope and intercept read in the order of Section 7. -/
def drawLabels (z : K) (M : Mat3 K) : Hesse → RatFunc K :=
  polynomials (affine (fun i => (drawPt z M i).1) (fun i => (drawPt z M i).2))

theorem nine_draw {μ : Mass K} [IsFiniteMeasure μ] {S : Finset (RatFunc K)}
    (h : CorrectOn μ S) (hz : z^3 = 1) (ne : z ≠ 1) (hm : retained z M)
    (hl : ∀ i, drawLabels z M i ∈ S) :
    μ {x | oddColors (drawLabels z M) x} = 4 ∧
    ∀ᵐ x ∂μ, oddColors (drawLabels z M) x → ∃ c : Swatch Hesse,
      x ∈ cylinderSet (drawLabels z M) c ∧ conclusion twelve (block c) :=
  ConcreteF.nine h z hz ne _ _ (draw_chart hz ne hm) (draw_injective hm) hl

#print axioms draw_chart
#print axioms nine_draw
end ConcreteF.Final
