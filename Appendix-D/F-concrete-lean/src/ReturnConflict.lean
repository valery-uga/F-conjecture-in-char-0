import ReturnFull
open scoped Classical NumberField
open NumberField RationalSections RationalSections.Localization RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.Physical ConcreteF.TriEnergy ConcreteF.Motions
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.TriEnergy.Positive (Family conflict)
open ConcreteF.TriEnergy.Signed (atCore)
open ConcreteF.LinearChild (loss pos top)
open ExplicitCurve (H E P Size)
open RatFunc (C X)
noncomputable section
namespace ConcreteF.Windows.Regular
set_option maxHeartbeats 1000000
set_option maxRecDepth 4700
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
open ConcreteF.TriEnergy.Residual.FixedField (frameSize star_paid)
variable {T : Table Ground} {p r s : ℕ} {f g : ↥(sites s) → T.Point → ℝ}

theorem direction_conflict (core : Core T) (big : primeP ≤ p) (low : jump 1000 p ≤ r)
    (room : r ≤ actionDepth) (sr : s ≤ r)
    {z : RatFunc Ground} (nz : z ≠ 0) (lin : isSection z) (dir : z ∈ opSet omegaK (jump 200 p))
    (hf : placed T z s (E (E r)) r (initialRate p) f)
    (hg : placed T z s (E (E r)) r (initialRate p) g) :
    mass T.wt (conflict T (fun i => Cert (plane p) (T.colors i)) f g (highLevel p)) ≤ loss p := by
  have hi := big.trans ((jump 200).grows p)
  have early := (Nat.add_le_add le_rfl (by decide : 2 ≤ 9)).trans
    ((SecondChart.plus_nine (p100 big)).trans (P_le_jump 200 _))
  have start : Residual.FixedField.starInput (jump 200 p) ≤ jump 201 p :=
    (star_paid hi).trans (Price.budget le_rfl)
  have paid : frameSize (jump 200 p) ≤ jump 204 p :=
    Price.budget (Price.budget (Price.budget start))
  have late : E (jump 204 p) ≤ jump 1000 p :=
    (Price.budget (show jump 204 p ≤ jump 204 p from le_rfl)).trans (jump_order (by decide) _)
  have fee : initialRate p ≤ loss (E (jump 204 p)) :=
    WordEst.inv_mono (p100 (big.trans (((jump 204).grows p).trans (E.grows _)))) late
  have nn : 0 ≤ initialRate p := (pos (big.trans ((jump 1000).grows _))).le
  have h := line_conflict core hi early nz lin dir paid ((E.grows _).trans (late.trans (low.trans room)))
    le_rfl (top hi) (WordEst.inv_mono (p100 big) ((jump 200).grows _)) (top big)
    (late.trans low) sr (raise_bound hf nn fee) (raise_bound hg nn fee)
  have clip := (Signed.clipSize_bounds (pos hi) (top hi) (pos big) (top big)).1
  have small : Signed.level (highLevel p) (loss p) ≤ highLevel p := by
    unfold Signed.level Signed.beta highLevel
    exact (div_le_self (div_nonneg (pos hi).le (by positivity)) (by norm_num : (1:ℝ) ≤ 32)).trans (div_le_self (pos hi).le (by linarith))
  refine (mass_mono T.wt_nn ?_).trans h
  rintro i ⟨hc,v,w,ne,hv,hw⟩
  exact ⟨hc,v,w,ne,small.trans hv,small.trans hw⟩

#print axioms direction_conflict
end ConcreteF.Windows.Regular
