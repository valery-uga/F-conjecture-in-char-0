import ObserveFinal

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
variable {π : J → PrimeOf Ground}

def place (π : J → PrimeOf Ground) (s : ℕ) (j : J) : AllPlaces Ground :=
  if Sum.inr (π j) ∈ sites s then Sum.inr (π j) else (Classical.arbitrary ↥(sites s)).val

def restrict {Y : Type*} [Zero Y] (π : J → PrimeOf Ground) (f : ↥(sites s) → Y) (j : J) :=
  if h : Sum.inr (π j) ∈ sites s then f ⟨_,h⟩ else 0

omit [Fintype J] in
theorem mem (π : J → PrimeOf Ground) (s : ℕ) (j : J) : place π s j ∈ sites s := by
  unfold place
  split
  · assumption
  exact (Classical.arbitrary ↥(sites s)).property

theorem total (inj : Function.Injective π) {Y : Type*} [Zero Y]
    (f : ↥(sites s) → Y) (q : Y → ℝ) (z : q 0 = 0) (nn : ∀ a, 0 ≤ q a) :
    ∑ j, q (restrict π f j) ≤ ∑ i, q (f i) := by
  let S := Finset.univ.filter (fun j => Sum.inr (π j) ∈ sites s)
  let e : ↥S ↪ ↥(sites s) := ⟨fun j => ⟨_,(Finset.mem_filter.mp j.property).2⟩,
    fun _ _ eq => Subtype.ext (inj (Sum.inr.inj (congrArg Subtype.val eq)))⟩
  have sub := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun i => q (f i))
    (Finset.subset_univ (Finset.univ.map e)) (fun _ _ _ => nn _)
  rw [Finset.sum_map] at sub
  refine le_trans ?_ sub
  have eq : ∑ j, q (restrict π f j) = ∑ j ∈ S, q (restrict π f j) := by
    refine (Finset.sum_subset (Finset.subset_univ S) ?_).symm
    intro j _ hj
    have h : Sum.inr (π j) ∉ sites s := by simpa [S] using hj
    rw [restrict,dif_neg h,z]
  rw [eq,←Finset.sum_attach]
  apply le_of_eq
  exact Finset.sum_congr rfl fun j _ => by rw [restrict,dif_pos (Finset.mem_filter.mp j.property).2]; rfl

#print axioms total
end Select
end ConcreteF.Windows.Observe
