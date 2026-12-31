import ObserveUse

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

theorem parameters (big : primeP ≤ x) (size : m ≤ P x)
    {a : Ground} (ha : RatFunc.C a ∈ opSet omegaK x) :
    ∃ F : Finset Ground, F.card = m ∧ (∀ s ∈ F, RatFunc.C s ∈ opSet omegaK (E x) ∧
      ∀ v ∈ sites x, placeNorm v (s-a) < (x:ℝ)⁻¹) := by
  induction m with
  | zero => exact ⟨∅,rfl,by simp⟩
  | succ m ih =>
    obtain ⟨F,eq,ok⟩ := ih (Nat.le_of_succ_le size)
    obtain ⟨s,out,depth,width⟩ := weak_step big le_rfl
      (primeP_prime.pos.trans_le big) (P.grows x) (sites x)
      (fun v h => ((sites_fin x v).mp h).trans (P.grows _))
      (fun _ => a) (fun _ _ => ha) F (eq.trans_le (Nat.le_of_succ_le size))
    refine ⟨insert s F,by rw [Finset.card_insert_of_notMem out,eq],?_⟩
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl|h
    · exact ⟨depth,width⟩
    exact ok z h

theorem param_list (big : primeP ≤ x) (size : m ≤ P x)
    {a : Ground} (ha : RatFunc.C a ∈ opSet omegaK x) :
    ∃ f : Fin m → Ground, Function.Injective f ∧
      ∀ i, RatFunc.C (f i) ∈ opSet omegaK (E x) ∧
        ∀ v ∈ sites x, placeNorm v (f i-a) < (x:ℝ)⁻¹ := by
  obtain ⟨F,eq,ok⟩ := parameters big size ha
  let e := (Fintype.equivFinOfCardEq (show Fintype.card ↥F = m by simpa using eq)).symm
  exact ⟨fun i => (e i).val,Subtype.val_injective.comp e.injective,fun i => ok _ (e i).property⟩

#print axioms param_list
end ConcreteF.Windows.Observe
