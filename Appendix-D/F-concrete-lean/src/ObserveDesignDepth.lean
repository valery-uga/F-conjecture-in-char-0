import ObserveDesign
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
theorem Anchor.depth (p : Anchor linear B h) : h ∈ opSet omegaK (B+4) := by
  obtain ⟨a,b,c,rfl,_,ha,hb,hc⟩ := p
  exact poly_depth ha hb hc

theorem Design.bounded (d : Design linear starred v B H M X Y Z) :
    Bounded (matrixDepth B H M) d.mat := by
  have ub := (E.grows B).trans (line_grows B)
  have lt := line_tiny B H M
  have u : d.u ∈ opSet omegaK (lineDepth B+4) := (Finset.mem_filter.mp d.short).1
  have x := opSet_mono _ (Nat.add_le_add ub le_rfl) d.anchor.1.depth
  have y := opSet_mono _ (Nat.add_le_add ub le_rfl) d.anchor.2.1.depth
  have z := opSet_mono _ (Nat.add_le_add ub le_rfl) d.anchor.2.2.depth
  have dir := opSet_mono _ lt (opSet_sub (opSet_add z u) (opSet_mono _ (Nat.le_succ _) y))
  have ts := d.tiny.2.1
  have two : C (2:Ground) ∈ opSet omegaK (tinyDepth B H M) := by
    rw [←one_add_one_eq_two,map_add,map_one]
    exact opSet_mono _ (by omega : 0+1 ≤ tinyDepth B H M)
      (opSet_add (opSet_one _ _) (opSet_one _ _))
  have p := opSet_mono _ (by omega : lineDepth B+4 ≤ tinyDepth B H M+1) y
  have depth : tinyDepth B H M+2 ≤ matrixDepth B H M := Nat.add_le_add le_rfl (by decide)
  have t : tinyDepth B H M+1 ≤ matrixDepth B H M := Nat.add_le_add le_rfl (by decide)
  constructor <;> simp only [mat,anchorMatrix]
  · exact opSet_mono _ depth (opSet_add p (opSet_mul two dir))
  · exact opSet_mono _ t (opSet_mul ts dir)
  · rw [map_div₀,map_neg]
    exact opSet_mono _ depth (opSet_div (opSet_neg two) (opSet_mono _ (Nat.le_succ _) ts))
  · rw [map_div₀,map_neg,map_one]
    exact opSet_mono _ depth (opSet_div (opSet_neg (opSet_one _ _)) (opSet_mono _ (Nat.le_succ _) ts))
  exact opSet_mono _ t (opSet_add (opSet_mono _ (by omega) (opSet_sub x y)) dir)

#print axioms Design.bounded
end ConcreteF.Windows.Observe
