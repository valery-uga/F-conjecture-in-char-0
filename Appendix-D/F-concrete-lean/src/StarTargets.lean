import StarJoin
import PoleWindowLocal

/-! The constant and homothety tests required for adjoining a pole. -/
open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.Motions
open ConcreteF.TriEnergy.Positive (Family)
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.LinearChild (loss pos top)
open ConcreteF.TwoCenter (dilation)
open ExplicitCurve (E P H Size)
open RationalSections.Localization (placeNorm AllPlaces)
open RatFunc (C X)
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 950000
set_option maxRecDepth 4600
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
open Regular (p100 advance planeLevel planeOut planeSeed planeCost)
variable {T : Table Ground} {p u s d n r : ℕ} {η : ℝ}
    {f : ↥(sites s) → T.Point → ℝ}

theorem targets (big : primeP ≤ s)
    (a : Family T f (fun i => tests false false i.val d (loss s)) η) (nn : 0 ≤ η) :
    Family T f (Signed.targets (Row.motion 1) (dilation 0) (sites s) (loss (E s)) d (E s)) η := by
  have le : loss (E s) ≤ loss s := WordEst.inv_mono (p100 big) (E.grows _)
  refine Family.relax T a nn le_rfl ?_
  intro i g h
  have z : placeNorm i.val 0 ≤ loss s := by rw [map_zero]; exact (pos big).le
  rcases Finset.mem_union.mp h with l|l
  · obtain ⟨x,m,w,rfl⟩ := (placeShifts_mem _ _).mp l
    rw [Row.motion,mul_one]
    refine test_mem.mpr ⟨small_translation m,translation_motion (pos big).le (d:=d) ?_⟩
    have zero : C (0:Ground) ∈ opSet omegaK d := by rw [map_zero]; exact opSet_zero _ _
    exact mem_box.mpr ⟨0,0,x,by simp [poly],by simp,zero,zero,m,z,z,
      (w _ (Finset.mem_singleton_self _)).trans le⟩
  obtain ⟨x,m,w,rfl⟩ := Signed.extMul_mem.mp l
  refine test_mem.mpr ⟨?_,1,0,x,0,0,0,?_,by simp,by simp,?_,z,
    (w _ (Finset.mem_singleton_self _)).trans le,z,z,z⟩
  · exact small_motion (by rw [Units.val_one,map_one]; exact opSet_one _ _)
      (by rw [map_zero]; exact opSet_zero _ _) m (by simp; exact opSet_zero _ _)
  · simp [dilation,poly]
  simpa only [Units.val_one,sub_self] using z

def poleSeed (u : ℕ) := jump 580 u

theorem pole_price (big : primeP ≤ u) :
    planeLevel (poleSeed u) ≤ loss (P (horCost u)) ∧
      planeLevel (poleSeed u) ≤ PoleWork.threshold u ∧
      E (PoleWork.fullDepth u) ≤ poleSeed u := by
  have b := (E_le_jump 0 _).trans (((jump 0).mono (PoleWork.prices big).2.2.2.2.1).trans
    (jump_comp (by decide : 0 < 580) (by decide)))
  have l : horCost u ≤ jump 214 u :=
    (Price.budget (Price.budget (((jump 210).mono (Regular.step_price u)).trans
      (jump_comp (by decide : 210 < 211) (by decide))))).trans (jump_order (by decide) _)
  have p : P (horCost u) ≤ jump 570 u :=
    (P_le_jump 0 _).trans (((jump 0).mono l).trans (jump_comp (by decide) (by decide)))
  have high := big.trans (((Nat.le_add_right u 9).trans (Regular.step_le big)).trans
    (((jump 210).grows _).trans ((E.grows _).trans ((E.grows _).trans (P.grows _)))))
  have small : planeLevel (poleSeed u) ≤ loss (jump 570 u) :=
    WordEst.inv_mono (p100 (high.trans p)) ((jump_order (by decide : 570 ≤ 580) u).trans
      (((jump 130).grows _).trans ((jump 3).grows _)))
  exact ⟨small.trans (WordEst.inv_mono (p100 high) p),small.trans (PoleWork.threshold_bound big),b⟩

#print axioms targets
#print axioms pole_price
end ConcreteF.Windows.Observe
