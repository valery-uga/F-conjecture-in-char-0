import ReturnScale

/-! Near-identity dilations at the pole in normalized coordinates. -/
open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.Motions ConcreteF.SecondChart
open ConcreteF.LinearChild (loss pos top)
open ConcreteF.CRT
open ConcreteF.TwoCenter (dilation dilation_apply)
open RationalSections.Localization (AllPlaces placeNorm)
open RatFunc (C X)
open ExplicitCurve (E)
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 1050000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
open Regular (p100)
variable {v : AllPlaces Ground} {w n d : ℕ} {a : Groundˣ} {c : Ground}
open ConcreteF.Pencil (frame)
open ConcreteF.TriEnergy.Positive (Family singles)
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open Regular (parentRow fromFrame frame_family)
variable {T : Table Ground} {s : ℕ} {x y z : Pt Ground} {η : ℝ} {h : Good x y z}
    {f : ↥(sites s) → (frame T (gT h)).Point → ℝ}

def retained (y z : Pt Ground) (s w d : ℕ) (i : ↥(sites s)) :=
  singles (Row.motion (sec z-sec y)) (sites s) d w i ∪ torus y z i.val d (loss w)

theorem original_family (big : primeP ≤ w) (wd : w ≤ d) (dep : d+3 ≤ n)
    (hc : C (pole x y z) ∈ opSet omegaK w)
    (fam : Family (frame T (gT h)) f (fun i => tests false false i.val n (loss w)) η) :
    Family T (fromFrame T (gT h) f) (retained y z s (E w) d) η := by
  refine frame_family fam ?_
  intro i u hu
  have nn := (pos big).le
  have le : loss (E w) ≤ loss w := WordEst.inv_mono (p100 big) (E.grows _)
  have dz := (Nat.le_add_right _ 3).trans dep
  have small (a : Ground) (m : C a ∈ opSet omegaK d)
      (near : placeNorm i.val a ≤ loss (E w)) :
      C a ∈ box false i.val n (loss w) := by
    have zero : C (0:Ground) ∈ opSet omegaK n := by rw [map_zero]; exact opSet_zero _ _
    have w0 : placeNorm i.val 0 ≤ loss w := by rw [map_zero]; exact nn
    exact mem_box.mpr ⟨0,0,a,by simp [poly],by simp,zero,zero,opSet_mono _ dz m,w0,w0,near.trans le⟩
  rcases Finset.mem_union.mp hu with left|right
  · obtain ⟨a,m,win,rfl⟩ := (placeShifts_mem _ _).mp left
    have hit := translation_motion (starred:=false) nn (small a m (win _ (Finset.mem_singleton_self _)))
    exact ⟨_,test_mem.mpr ⟨small_translation (opSet_mono _ dz m),hit⟩,(charts_parent h a).symm⟩
  rcases Finset.mem_union.mp right with left|right
  · obtain ⟨a,m,win,rfl⟩ := Signed.extMul_mem.mp left
    have z : placeNorm i.val 0 ≤ loss w := by rw [map_zero]; exact nn
    refine ⟨dilation 0 a,test_mem.mpr ⟨?_,1,0,a,0,0,0,?_,by simp,by simp,?_,z,
      (win _ (Finset.mem_singleton_self _)).trans le,z,z,z⟩,through_scale h a⟩
    · exact small_motion (by rw [Units.val_one,map_one]; exact opSet_one _ _)
        (by rw [map_zero]; exact opSet_zero _ _) (opSet_mono _ dz m) (by simp; exact opSet_zero _ _)
    · simp [dilation,poly]
    simpa only [Units.val_one,sub_self] using z
  obtain ⟨a,m,win,rfl⟩ := Signed.extMul_mem.mp right
  exact ⟨_,back_test big wd dep hc m (win _ (Finset.mem_singleton_self _)),Child.chart_move h a⟩

#print axioms original_family
end ConcreteF.Windows.Observe
