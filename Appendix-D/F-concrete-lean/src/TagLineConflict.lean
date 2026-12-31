import TagFrameFamily

/-! Arbitrarily small conflicts on the original regular event. -/
open scoped Classical NumberField
open NumberField RationalSections RationalSections.Localization RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.Physical ConcreteF.TriEnergy ConcreteF.Motions
open ConcreteF.TriEnergy.Residual.FixedField (sites sites_mono sites_fin million starRate starScalars
  frameSize frame_big star_small star_precision regular_exclusion)
open ConcreteF.TriEnergy.Positive (Family singles conflict consistent_ground)
open ConcreteF.TriEnergy.Signed (atCore moveConst)
open ExplicitCurve (P E)
noncomputable section
namespace ConcreteF.Windows.Regular
set_option maxHeartbeats 800000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {T : Table Ground} {p x s t r : ℕ} {τ δ : ℝ} {f g : ↥(sites s) → T.Point → ℝ}

theorem line_conflict (core : Core T) (big : primeP ≤ x) (early : p+2 ≤ x)
    {h : RatFunc Ground} (nz : h ≠ 0) (lin : isSection h) (dir : h ∈ opSet omegaK x)
    (paid : frameSize x ≤ t) (room : t ≤ actionDepth)
    (lo : LinearChild.loss x ≤ τ) (hi : τ ≤ 1)
    (cost : LinearChild.loss x ≤ δ) (one : δ ≤ 1)
    (late : E t ≤ r) (low : s ≤ r)
    (hf : Family T f (singles (Row.motion h) (sites s) (E (E r)) r) (LinearChild.loss (E t)))
    (hg : Family T g (singles (Row.motion h) (sites s) (E (E r)) r) (LinearChild.loss (E t))) :
    mass T.wt (conflict T (fun i => Cert (plane p) (T.colors i)) f g (Signed.level τ δ)) ≤ δ := by
  have ft := frame_big big
  have high := ft.trans paid
  have xt := (Residual.FixedField.frame_le x).trans paid
  have tr := (E.grows _).trans late
  have ap := (LinearChild.pos big).trans_le lo
  have dp := (LinearChild.pos big).trans_le cost
  have ep := (WordEst.inv_mono (p100 ft) paid).trans (star_precision big)
  have pp := (LinearChild.pos high).trans_le ep
  have zz := Residual.FixedField.star_ge x
  have limit : TranslationExclusion T (fun i => Cert (plane p) (T.colors i))
      ((starScalars x).image (Row.motion h)) (Residual.FixedField.exclusionLoss τ δ) (starRate x) :=
    Row.regular_linear T (Residual.FixedField.loss_bounds ap hi dp one) ((p100 big).trans zz)
      (Residual.FixedField.loss_inverse big lo cost) nz lin (opSet_mono _ zz dir)
      ((plane_depth p).trans (opSet_mono _ (early.trans zz))) (plane_linear p) core.tests
      core.expand (paid.trans room) _ (fun _ a => a)
  have tau := (WordEst.inv_mono (p100 big) xt).trans lo
  have de := (WordEst.inv_mono (p100 big) xt).trans cost
  have size := (Signed.levels_le_pow (million high) tau de ep).trans
    ((Row.Sc.pow_le_P (p100 high) (by decide)).trans ((Budget.ground_le_E _).trans late))
  have rate : LinearChild.loss (E t) ≤ separationError (Signed.level τ δ) (δ/10^6) (starRate x) := by
    have tp : (0:ℝ) < t := Nat.cast_pos.mpr (primeP_prime.pos.trans_le high)
    refine le_trans ?_ (Signed.cut_error_lower (million high) tau de ep)
    apply inv_anti₀ (pow_pos tp _)
    exact_mod_cast (Row.Sc.pow_le_P (p100 high) (by decide : 48 ≤ 125)).trans (Budget.ground_le_E _)
  have pos := (LinearChild.pos (high.trans (E.grows _))).le
  have z := Signed.cut_separations (Row.motion h) (sites s) (Alignment.shift0 h) (Row.motion_add h) ft (paid.trans tr)
    (primeP_prime.pos.trans_le (high.trans tr)) le_rfl
    (fun v hv => ((sites_fin s v).mp hv).trans (low.trans (P.grows _)))
    (Z := starScalars x) (star_small big) ap hi dp one pp size T
    (fun i => Cert (plane p) (T.colors i)) limit
  refine le_trans ?_ (show 4*(δ/10^6) ≤ δ by linarith only [dp])
  refine Positive.consistent T (pos.trans rate) (raise_bound hf pos rate) (raise_bound hg pos rate)
    (Positive.cuts_subset (Row.motion h)) (Positive.cuts_subset (Row.motion h)) ?_
  rw [show 4*(δ/10^6)/4 = δ/10^6 by ring]
  exact z

#print axioms line_conflict
end ConcreteF.Windows.Regular
