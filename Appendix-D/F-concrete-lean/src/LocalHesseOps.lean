import LocalHesseDraw
import MarksOps

/-!
# Operation-depth bound for the marks of a single placement

The cube root and the nine matrix entries may be arbitrary constants
already represented by expressions of depth d. Every member of this
Hesse configuration then has depth at most d+7.
-/
open Set MeasureTheory
open scoped Classical Matrix ENNReal
open RationalSections.Rooted RationalSections.LabelHeight
open RationalSections.Blocks.IntegralHesse (col)
noncomputable section
namespace ConcreteF.Final

variable {K : Type*} [Field K] {w z : K} {d : ℕ} {M : Mat3 K}

private theorem hcol_shape (z : K) (i : Hesse) (j : Fin 3) :
    hcol z i j = 0 ∨ hcol z i j = 1 ∨ hcol z i j = -1 ∨
      hcol z i j = -z ∨ hcol z i j = 1 + z := by
  have coord (a b c : K) : ![a,b,c] 2 = c := rfl
  obtain ⟨g,r⟩ := i
  fin_cases g <;> fin_cases r <;> fin_cases j <;> simp [hcol,col,evalPair,coord]

theorem hcol_mem_ops (hz : RatFunc.C z ∈ opSet w d) (i : Hesse) (j : Fin 3) :
    RatFunc.C (hcol z i j) ∈ opSet w (d+1) := by
  rcases hcol_shape z i j with h|h|h|h|h
  · rw [h,map_zero]; exact opSet_zero _ _
  · rw [h,map_one]; exact opSet_one _ _
  · rw [h,map_neg,map_one]; exact opSet_neg (opSet_one _ _)
  · rw [h,map_neg]; exact opSet_neg hz
  rw [h,map_add,map_one]; exact opSet_add (opSet_one _ _) hz

theorem mul_hcol_mem_ops (hz : RatFunc.C z ∈ opSet w d)
    (hm : ∀ i j, RatFunc.C (M i j) ∈ opSet w d) (i : Hesse) (j : Fin 3) :
    RatFunc.C ((M *ᵥ hcol z i) j) ∈ opSet w (d+4) := by
  have aux (r : Fin 3) :
      RatFunc.C (M j r * hcol z i r) ∈ opSet w (d+2) := by
    rw [map_mul]
    exact opSet_mul (opSet_mono w (Nat.le_succ _) (hm j r)) (hcol_mem_ops hz i r)
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, map_add]
  exact opSet_add (opSet_add (aux 0) (aux 1)) (opSet_mono w (Nat.le_succ _) (aux 2))

theorem drawPt_mem_ops (hz : RatFunc.C z ∈ opSet w d)
    (hm : ∀ i j, RatFunc.C (M i j) ∈ opSet w d) (i : Hesse) :
    RatFunc.C (drawPt z M i).1 ∈ opSet w (d+5) ∧
    RatFunc.C (drawPt z M i).2 ∈ opSet w (d+5) := by
  have aux (j : Fin 3) :
      RatFunc.C (Ring.inverse ((M *ᵥ hcol z i) 2) * ((M *ᵥ hcol z i) j)) ∈ opSet w (d+5) := by
    rw [Ring.inverse_eq_inv,mul_comm,← div_eq_mul_inv,map_div₀]
    exact opSet_div (mul_hcol_mem_ops hz hm i j) (mul_hcol_mem_ops hz hm i 2)
  exact ⟨aux 0,aux 1⟩

theorem drawLabels_eq (z : K) (M : Mat3 K) (i : Hesse) :
    drawLabels z M i = RatFunc.C (drawPt z M i).1 * RatFunc.X + RatFunc.C (drawPt z M i).2 := by
  simp only [drawLabels,polynomials,affine,liftP,map_add,map_mul,
    RatFunc.algebraMap_X,RatFunc.algebraMap_C]

theorem draw_mem_ops (hz : RatFunc.C z ∈ opSet w d)
    (hm : ∀ i j, RatFunc.C (M i j) ∈ opSet w d) (i : Hesse) :
    drawLabels z M i ∈ opSet w (d+7) := by
  rw [drawLabels_eq]
  obtain ⟨a,b⟩ := drawPt_mem_ops hz hm i
  exact opSet_add (opSet_mul a (opSet_X _ _)) (opSet_mono w (Nat.le_succ _) b)

theorem nine_opSet {μ : Mass K} [IsFiniteMeasure μ]
    (h : CorrectOn μ (opSet w (d+7))) (hz : z^3 = 1) (ne : z ≠ 1) (hm : retained z M)
    (ez : RatFunc.C z ∈ opSet w d) (em : ∀ i j, RatFunc.C (M i j) ∈ opSet w d) :
    μ {x | oddColors (drawLabels z M) x} = 4 ∧
    ∀ᵐ x ∂μ, oddColors (drawLabels z M) x → ∃ c : Swatch Hesse,
      x ∈ cylinderSet (drawLabels z M) c ∧ conclusion twelve (block c) :=
  nine_draw h hz ne hm (draw_mem_ops ez em)

#print axioms draw_mem_ops
#print axioms nine_opSet
end ConcreteF.Final
