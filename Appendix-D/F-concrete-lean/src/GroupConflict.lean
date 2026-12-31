import GroupSelect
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
variable {T : Table Ground} {p r : ℕ} {f g : ↥(sites r) → T.Point → ℝ}

def fine (p : ℕ) := jump 20 p

theorem fresh_conflict (core : Core T) (big : primeP ≤ p) (low : jump 1000 p ≤ r)
    (room : r ≤ actionDepth)
    (hf : placed T 1 r (E (E r)) r (initialRate p) f)
    (hg : placed T 1 r (E (E r)) r (initialRate p) g) :
    mass T.wt (conflict T (fun i => Cert (plane p) (T.colors i)) f g (highLevel (fine p))) ≤ loss (fine p) := by
  have hi := big.trans ((jump 201).grows p)
  have early := (Nat.add_le_add le_rfl (by decide : 2 ≤ 9)).trans
    ((SecondChart.plus_nine (p100 big)).trans (P_le_jump 201 _))
  have start : Residual.FixedField.starInput (jump 201 p) ≤ jump 202 p :=
    (star_paid hi).trans (Price.budget le_rfl)
  have paid : frameSize (jump 201 p) ≤ jump 205 p :=
    Price.budget (Price.budget (Price.budget start))
  have late : E (jump 205 p) ≤ jump 1000 p :=
    (Price.budget (show jump 205 p ≤ jump 205 p from le_rfl)).trans (jump_order (by decide) _)
  have fee : initialRate p ≤ loss (E (jump 205 p)) :=
    WordEst.inv_mono (p100 (big.trans (((jump 205).grows p).trans (E.grows _)))) late
  have nn : 0 ≤ initialRate p := (pos (big.trans ((jump 1000).grows _))).le
  have fq : primeP ≤ fine p := big.trans ((jump 20).grows p)
  have smallq : loss (jump 201 p) ≤ loss (fine p) :=
    WordEst.inv_mono (p100 fq) (jump_order (by decide) _)
  have h := line_conflict core hi early (h:=1) one_ne_zero ⟨0,1,by simp [lin]⟩
    (opSet_one _ _) paid ((E.grows _).trans (late.trans (low.trans room)))
    le_rfl (top hi) smallq (top fq)
    (late.trans low) le_rfl (raise_bound hf nn fee) (raise_bound hg nn fee)
  have clip := (Signed.clipSize_bounds (pos hi) (top hi) (pos fq) (top fq)).1
  have small : Signed.level (loss (jump 201 p)) (loss (fine p)) ≤ highLevel (fine p) := by
    have fq2 := fq.trans ((jump 200).grows (fine p))
    refine le_trans ?_ (show loss (jump 201 p) ≤ highLevel (fine p) from
      WordEst.inv_mono (p100 fq2) (jump_comp (by decide) (by decide)))
    unfold Signed.level Signed.beta
    exact (div_le_self (div_nonneg (pos hi).le (by positivity)) (by norm_num : (1:ℝ) ≤ 32)).trans (div_le_self (pos hi).le (by linarith))
  refine (mass_mono T.wt_nn ?_).trans h
  rintro i ⟨hc,v,w,ne,hv,hw⟩
  exact ⟨hc,v,w,ne,small.trans hv,small.trans hw⟩

#print axioms fresh_conflict
end ConcreteF.Windows.Regular
