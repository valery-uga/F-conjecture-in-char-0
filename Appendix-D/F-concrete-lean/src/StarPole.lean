import StarTargets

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

variable {b : ℕ}
open ConcreteF.JointWindow (UnitVector Across)
open Regular (DoubleDelayed emptyAt)

theorem full_pole (w : Bool) (core : ChartCore T) (big : primeP ≤ p) (le : p+2 ≤ u)
    (K : Size) (early : E (PoleWork.fullDepth u) ≤ s)
    (room : H 9 (H 5 K) (E s) ≤ actionDepth)
    (paid : jump 561 u ≤ actionDepth) (fee : loss s ≤ η) (one : η ≤ 1) :
    ∃ r, s ≤ r ∧ K r ≤ H 9 (H 5 K) (E s) ∧ ∃ f : T.Point → ℝ, UnitVector T f ∧
      Across T f (Row.motion (poleDir w)) (sites r) (loss r) (K r) (2*η) ∧
      mass T.wt (fun i => childAt T p i ∧ f (row T T.core i) < PoleWork.threshold u) ≤ 18*loss u := by
  cases w
  · exact PoleWork.uniform core.core K big ((Nat.le_add_right _ _).trans le) paid early fee one room
  exact PoleWork.other core K big le paid early fee one room

theorem pole_bill (K : Size) (s : ℕ) :
    H 9 (H 5 (H 0 K)) (E (E s)) ≤ rise K 30 s := by
  have first : H 0 K ≤ rise K 10 := by rw [rise_eq]; exact ExplicitCurve.levels_mono (by decide) _
  have next : H 5 (H 0 K) ≤ rise K 11 :=
    fun x => ((H 5).mono first x).trans (rise_next K (by decide) x)
  exact ((H 9).mono next _).trans ((rise_next K (by decide) _).trans
    (((rise K 12).mono (Price.budget (E_le_jump 0 _))).trans (rise_after K (by decide) (by decide))))

theorem pole_start (K : Size) (b : ℕ) :
    H 1262 (rise K 30) (E (planeCost b)) ≤ H 1264 K b := by
  have le := rise_order K (by decide : 30 ≤ 1262)
  have h : E (planeCost b) ≤ jump 156 b := Price.budget le_rfl
  rw [←rise_eq K 1264]
  exact ((H 1262).mono le _).trans ((rise_next K le_rfl _).trans
    (((rise K 1263).mono h).trans (rise_after K (by decide) (by decide))))

#print axioms pole_bill
end ConcreteF.Windows.Observe
