import ObserveRowClose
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

def gridDepth (B H M : ℕ) := Fluct.MatrixDepth.quadSize (lineDepth B) (Fin H) (Fin M) + 6

theorem grid_grows (B H M : ℕ) : lineDepth B+6 ≤ gridDepth B H M := by
  unfold gridDepth Fluct.MatrixDepth.quadSize
  omega

def grid (M : ℕ) (j : Fin M) : Ground := j.val

theorem grid_small (hm : M ≤ B) (j : Fin M) :
    C (grid M j) ∈ opSet omegaK (lineDepth B) := by
  rw [grid,map_natCast]
  exact opSet_mono _ (j.isLt.le.trans (hm.trans (((E.grows B).trans (E.grows _)).trans
    (Nat.le_add_right _ 2)))) (nat_depth _ _)

theorem grid_inj (M : ℕ) : Function.Injective (grid M) := by
  intro i j eq
  exact Fin.ext (Nat.cast_injective (R:=Ground) eq)

variable {J : Type} (r : J → Fin H → Ground)

theorem grid_cost (hm : M ≤ B) (hk : K ≤ B) (j : J)
    (hr : ∀ l, C (r j l) ∈ opSet omegaK (lineDepth B))
    (i : Fin H) (s : Fluct.Draw (Fin H) (Fin M) K)
    (f : Triple Ground → Ground) (sel : ∀ p, f p = p.1 ∨ f p = p.2.1 ∨ f p = p.2.2)
    (a : Fin M) :
    C (f (trip r (digits r (independent (fun _ => grid M))) i j s) + grid M a) ∈
      opSet omegaK (gridDepth B H M) := by
  have le : B ≤ lineDepth B := ((E.grows _).trans (E.grows _)).trans (Nat.le_add_right _ 2)
  have large : lineDepth B ≤ Fluct.MatrixDepth.quadSize (lineDepth B) (Fin H) (Fin M) := by
    unfold Fluct.MatrixDepth.quadSize
    omega
  have d := Fluct.MatrixDepth.delta_small hr (grid_small hm) (hk.trans le) s
  have cap := Fluct.labels_small (opSet_mono _ large (hr i)) d
  rw [map_add]
  apply opSet_add _ (opSet_mono _ (large.trans (Nat.le_add_right _ 5)) (grid_small hm a))
  rcases sel (trip r (digits r (independent (fun _ => grid M))) i j s) with w|w|w
  · rw [w]; exact cap.1
  · rw [w]; exact cap.2.1
  rw [w]; exact cap.2.2

#print axioms grid_cost
end ConcreteF.Windows.Observe
