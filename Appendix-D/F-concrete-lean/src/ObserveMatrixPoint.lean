import ObserveTiny
/-! A uniform bound for the three interpolation coefficients at all places. -/
open scoped Classical
open ConcreteF.CRT ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy.Signed
open RationalSections RationalSections.LabelHeight
open RationalSections.Localization (AllPlaces placeNorm)
open RatFunc (C)
open ExplicitCurve (P E)
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {x : ℕ} {a b c : Ground}
variable {m d : ℕ} {A : Type} {v : AllPlaces Ground} {s : ℕ}
    {u y z : A → Ground} {linear starred : Bool}

open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.TriEnergy
variable {N : ℕ}
variable {T : Table Ground} {g : Posn Ground} {f : T.Point → ℝ} {δ : ℝ}
variable {B : ℕ} {h l : RatFunc Ground}
open Fluct (anchorMatrix)
variable {r σ : Ground} {X Y Z u : RatFunc Ground}
open Fluct (delta trip digits independent)
open RationalSections.FourShifts (Triple)
variable {H M K : ℕ}

def matrixDepth (B H M : ℕ) := tinyDepth B H M+10

theorem line_tiny (B H M : ℕ) : lineDepth B+6 ≤ tinyDepth B H M :=
  (grid_grows _ _ _).trans (tiny_grows _ _ _)

theorem point_close (big : primeP ≤ B) (hv : v ∈ sites B) (tiny : Tiny B H M σ)
    (dir : h ∈ box linear v (lineDepth B) (rowPrice B))
    (near : l ∈ box linear v (lineDepth B+7) (11*margin B))
    {t : Ground} (ht : C t ∈ opSet omegaK (gridDepth B H M)) :
    l+C t*(C σ*h) ∈ box linear v (matrixDepth B H M) ((B:ℝ)⁻¹/2) := by
  have up := line_tiny B H M
  have lo := tiny_grows B H M
  have g : C (t*σ) ∈ opSet omegaK (tinyDepth B H M + 1) := by
    rw [map_mul]
    exact opSet_mul (opSet_mono _ lo ht) tiny.2.1
  have y := box_scale (box_mono (by omega : lineDepth B ≤ tinyDepth B H M+1) le_rfl dir)
    g (tiny.2.2 v hv t ht)
  have z := box_add (box_mono (by omega : lineDepth B+7 ≤ tinyDepth B H M+2) le_rfl near) y
  rw [←mul_assoc,←map_mul]
  exact box_mono (by unfold matrixDepth; omega) ((show 11*margin B+margin B = 12*margin B by ring).trans_le
    (margin_small big)) z

theorem point_general (hm : M ≤ B) (tiny : Tiny B H M σ)
    (gen : General linear starred (lineDepth B) h) (t : Ground) {i j : Fin M} (ne : i ≠ j) :
    General linear starred (matrixDepth B H M)
      ((l+C (t+grid M j)*(C σ*h))-(l+C (t+grid M i)*(C σ*h))) := by
  have up := line_tiny B H M
  have d := opSet_sub (grid_small hm j) (grid_small hm i)
  have g : C ((grid M j-grid M i)*σ) ∈ opSet omegaK (tinyDepth B H M+1) := by
    rw [map_mul,map_sub]
    exact opSet_mul (opSet_mono _ (by omega) d) tiny.2.1
  have eq : (l+C (t+grid M j)*(C σ*h))-(l+C (t+grid M i)*(C σ*h)) =
      C ((grid M j-grid M i)*σ)*h := by simp only [map_add,map_mul,map_sub]; ring
  rw [eq]
  exact general_up (general_scale (general_up gen (by omega : lineDepth B ≤ tinyDepth B H M+1))
    (mul_ne_zero (sub_ne_zero.mpr ((grid_inj M).ne ne.symm)) tiny.1) g)
    (by unfold matrixDepth; omega)

#print axioms point_close
#print axioms point_general
end ConcreteF.Windows.Observe
