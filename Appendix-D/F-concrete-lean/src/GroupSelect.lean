import GroupRestrict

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
open RationalSections.Localization (PrimeOf)
variable {s : ℕ}

namespace Select
variable {π : J → PrimeOf Ground} {g : Posn Ground} {star : Bool}

def system (a : System T t x j0 (fun _ => g) star (Subtype.val : ↥(sites s) → AllPlaces Ground))
    (inj : Function.Injective π) (sx : s ≤ x) :
    System T t x j0 (fun _ => g) star (place π s) where
  f := restrict π a.f
  d := restrict π a.d
  nn j := by
    unfold restrict
    split
    · exact a.nn _
    exact le_rfl
  size := (total inj a.f (sqNorm T) (sqNorm_zero T) (sqNorm_nn T)).trans a.size
  cost := (total inj a.d (fun r => r^2) (by norm_num) (fun _ => sq_nonneg _)).trans a.cost
  frame _ := a.frame (Classical.arbitrary _)
  place j := sites_mono sx (mem _ _ _)
  supply j := by
    by_cases h : Sum.inr (π j) ∈ sites s
    · simp only [place,if_pos h,restrict,dif_pos h]
      exact a.supply ⟨_,h⟩
    simp only [restrict,dif_neg h]
    refine ⟨finiteVec_zero _,le_rfl,?_⟩
    intro y _ _
    change rootNorm T (0-0) ≤ 0
    rw [sub_zero,rootNorm_zero]

def pack {d : Face} (a : Pack T t x j0 (fun _ => d) (Subtype.val : ↥(sites s) → AllPlaces Ground))
    (inj : Function.Injective π) (sx : s ≤ x) :
    Pack T t x j0 (fun _ => d) (place π s) where
  labels _ := a.labels (Classical.arbitrary _)
  main := system a.main inj sx
  side k := system (a.side k) inj sx

theorem covered {d : Face} (a : Pack T t x j0 (fun _ => d) (Subtype.val : ↥(sites s) → AllPlaces Ground))
    (inj : Function.Injective π) (sx : s ≤ x)
    {j : J} {l : ↥(sites s)} {b : T.Active} {τ : ℝ} (eq : l.val = Sum.inr (π j))
    (h : a.cover τ l b) : (pack a inj sx).cover τ j b := by
  have mem : Sum.inr (π j) ∈ sites s := eq ▸ l.property
  have same : (⟨_,mem⟩ : ↥(sites s)) = l := Subtype.ext eq.symm
  simpa only [Pack.cover,pack,system,restrict,dif_pos mem,same] using h

#print axioms covered
end Select
end ConcreteF.Windows.Observe
