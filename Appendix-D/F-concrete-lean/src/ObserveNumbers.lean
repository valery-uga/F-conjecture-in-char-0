import ObserveHorizontal

open scoped Classical
open ExplicitCurve RationalSections
open ConcreteF.CRT ConcreteF.CRT.Lattice ConcreteF.Final
open ConcreteF.TriEnergy ConcreteF.TriEnergy.Signed
open ConcreteF.TriEnergy.Residual.FixedField
open ConcreteF.JointWindow (inner)
open RationalSections.Localization (placeNorm AllPlaces)
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 1200000
set_option maxRecDepth 4900
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {x m : ℕ}
namespace Horizontal
theorem numbers (big : primeP ≤ x) (size : m ≤ P x) :
    ∃ F : Finset Ground, F.card = m ∧ (∀ s ∈ F, s ≠ 0 ∧ RatFunc.C s ∈ opSet omegaK (E x) ∧
      ∀ v ∈ sites x, placeNorm v s < (x:ℝ)⁻¹) := by
  induction m with
  | zero => exact ⟨∅,rfl,by simp⟩
  | succ m ih =>
    obtain ⟨F,eq,ok⟩ := ih (Nat.le_of_succ_le size)
    obtain ⟨s,out,depth,width⟩ := weak_step big le_rfl
      (primeP_prime.pos.trans_le big) (P.grows x) (sites x)
      (fun v h => ((sites_fin x v).mp h).trans (P.grows _))
      (fun _ => 0) (fun _ _ => by rw [map_zero]; exact opSet_zero _ _) (insert 0 F)
      ((Finset.card_insert_le _ _).trans (by omega))
    simp only [Finset.mem_insert,not_or] at out
    refine ⟨insert s F,by rw [Finset.card_insert_of_notMem out.2,eq],?_⟩
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl|h
    · exact ⟨out.1,depth,fun v hv => by simpa using width v hv⟩
    exact ok z h

structure Grid (x m : ℕ) where
  value : Fin m → Ground
  inj : Function.Injective value
  ne : ∀ i, value i ≠ 0
  plus : ∀ i, 1 + value i ≠ 0
  minus : ∀ i, 1 - value i ≠ 0
  depth : ∀ i, RatFunc.C (value i) ∈ opSet omegaK (E x)
  tiny : ∀ i v, v ∈ sites x → placeNorm v (value i) ≤ (x:ℝ)⁻¹

theorem grid_exists (big : primeP ≤ x) (size : m ≤ P x) : Nonempty (Grid x m) := by
  obtain ⟨F,eq,ok⟩ := numbers big size
  let f := (Fintype.equivFinOfCardEq (show Fintype.card ↥F = m by simpa using eq)).symm
  have all (i) := ok _ (f i).property
  obtain ⟨v⟩ := sites_nonempty x
  have small (i) := ((all i).2.2 v.val v.property).trans_le (LinearChild.top big)
  refine ⟨⟨fun i => (f i).val,Subtype.val_injective.comp f.injective,fun i => (all i).1,
    ?_,?_,fun i => (all i).2.1,fun i v h => ((all i).2.2 v h).le⟩⟩
  · intro i hi
    have h := small i
    rw [eq_neg_of_add_eq_zero_right hi,map_neg_eq_map,map_one] at h
    exact lt_irrefl _ h
  intro i hi
  have h := small i
  rw [←sub_eq_zero.mp hi,map_one] at h
  exact lt_irrefl _ h
#print axioms grid_exists
end Horizontal
end ConcreteF.Windows.Observe
