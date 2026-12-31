import ObservePack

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

abbrev expanded (T : Table Ground) := T.expand omegaK actionDepth

def includeRows (T : Table Ground) (J : Type) :
    J × T.Active ↪ Rows T J (expanded T) where
  toFun z := (z.1,(⟨z.2.1.val,core_subset_expand T omegaK actionDepth z.2.1.property⟩,z.2.2))
  inj' := by
    rintro ⟨j,⟨⟨x,hx⟩,i⟩⟩ ⟨k,⟨⟨y,hy⟩,l⟩⟩ e
    simp only [Prod.mk.injEq,Subtype.mk.injEq] at e ⊢
    exact e

theorem core_sum (F : J → T.Active → Prop) (Q : Rows T J (expanded T) → Prop)
    (sub : ∀ j i, F j i → Q (includeRows T J (j,i))) :
    ∑ j, mass T.wt (F j) ≤ mass (volume T J (expanded T)) Q := by
  unfold mass
  rw [← Fintype.sum_prod_type' (fun j i => T.wt i * flag (F j i))]
  let W := fun b => volume T J (expanded T) b * flag (Q b)
  have h := Finset.sum_le_sum_of_subset_of_nonneg
    (f:=W) (Finset.subset_univ (Finset.univ.map (includeRows T J)))
    (fun _ _ _ => mul_nonneg (volume_nn _ _ _ _) (flag_nn _))
  rw [Finset.sum_map] at h
  refine le_trans (Finset.sum_le_sum fun a _ => ?_) h
  change T.wt a.2 * flag (F a.1 a.2) ≤ T.wt a.2 * flag (Q (includeRows T J a))
  apply mul_le_mul_of_nonneg_left _ (T.wt_nn _)
  by_cases ha : F a.1 a.2
  · rw [flag_true ha,flag_true (sub _ _ ha)]
  rw [flag_false ha]; exact flag_nn _

#print axioms core_sum
end ConcreteF.Windows.Observe
