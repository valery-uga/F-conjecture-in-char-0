import ObserveMain

/-! A bounded witness for the full quadratic group supplies both its
quadratic chart and the linear restriction used in the starred case. -/
open scoped Classical
open ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy
open ConcreteF.TriEnergy.Residual.FixedField (sites sites_mono)
open RationalSections.Localization (AllPlaces placeNorm)
open ExplicitCurve (E)
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 950000
set_option maxRecDepth 4600
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
open Counts

variable {T : Table Ground} {J : Type} [Fintype J] {t x j0 : ℕ}
open RatFunc (X C)
open ConcreteF.SecondChart
open Horizontal
variable {v : J → AllPlaces Ground} {d : J → Face}
open ConcreteF.Row (core_subset_expand)
open TriEnergy.Signed (atCore)

namespace Pack
variable (a : Pack T t x j0 d v) {τ : ℝ}

theorem finish (core : Core T) (big : primeP ≤ t) (le : E t ≤ x)
    (room : jump 24 (jump j0 x) ≤ actionDepth) (ht : 0 < τ) (one : τ ≤ 1)
    (k : Fin 3) (u : J → RatFunc Ground)
    (hu : ∀ j, u j ∈ box true (v j) (jump j0 x) ((reach x:ℝ)⁻¹/2)) :
    ∑ j, mass T.wt (fun b => a.hit τ j b ∧
      T.colors b (original (d j) k + u j) ≠ k.succ) ≤
        132*Real.sqrt (Real.sqrt (loss t))/τ^3 := by
  obtain ⟨i,⟨p⟩,hi⟩ := a.choose big le
  let c := a.children big le room p
  let G := fun y : Rows T J (expanded T) => ∃ j b, a.hit τ j b ∧ includeRows T J (j,b) = y
  have main := a.parent (base_low x (steps t) (i+1))
  have old (y) (hy : G y) : Horizontal.old (a.series none) d (expanded T) y := by
    obtain ⟨j,b,h,rfl⟩ := hy
    exact h.1
  have baseHigh (y) (hy : G y) : τ ≤ weightAt (a.series none) (expanded T) y := by
    obtain ⟨j,b,h,rfl⟩ := hy
    exact trim_hit (b:=cutoffDepth (jump j0 x)) one (duration_pos big)
      (u:=TriEnergy.row T T.core b) b.1.property h.2.1
  have childHigh (l y) (hy : G y) : τ ≤ weightAt (c.full l) (expanded T) y := by
    obtain ⟨j,b,h,rfl⟩ := hy
    exact trim_hit (b:=cutoffDepth (jump j0 x)) one (duration_pos big)
      (u:=TriEnergy.row T T.core b) b.1.property (h.2.2 l)
  have rates := timed j0 big le ((jump_order (by decide : 23 ≤ 24) _).trans room) hi
  have mv := main.result (p none) c (a.main.support _ _ big le room)
    (a.main.norm _ _) rates (small_errors big).1 (LinearChild.top big) core (Finset.Subset.refl _)
    old ht childHigh one baseHigh k u (fun j => a.fit big le hi j (hu j))
  refine (core_sum _ _ ?_).trans mv
  rintro j b ⟨h,no⟩
  exact ⟨⟨j,b,h,rfl⟩,no⟩

#print axioms finish
end Pack
end ConcreteF.Windows.Observe
