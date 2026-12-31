import TagAdaptiveFirst
import TagScalar

/-! Any localized scalar action may carry an affine translation on a regular event. -/
open scoped Classical
open RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.Physical ConcreteF.TriEnergy ConcreteF.Motions
open ConcreteF.TriEnergy.Residual.FixedField
open ConcreteF.TriEnergy.Positive (Family)
open ConcreteF.TriEnergy.Signed (atCore workPrecision workError)
open ConcreteF.JointWindow (UnitVector Across)
open ConcreteF.TwoCenter (dilation dilation_apply)
open ConcreteF.LinearChild (loss pos top)
open ExplicitCurve (H E P Size)
noncomputable section
namespace ConcreteF.Windows.Regular
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

theorem arbitrary_center {m : Posn Ground} (sm : small omegaK actionDepth m)
    (z : RatFunc Ground) (r : Groundˣ) :
    m*dilation z r = dilation (m z) r*m := by
  obtain ⟨a,b,u,v,_,_,_,_,eq⟩ := sm
  ext1 w
  simp only [Equiv.Perm.mul_apply,dilation_apply,eq,map_add,map_mul,map_sub,sub_const]
  ring

variable {T : Table Ground} {p x r s w : ℕ} {τ δ η ρ : ℝ}
  {f : ↥(sites s) → T.Point → ℝ} {g : T.Point → ℝ} {h z : RatFunc Ground}

theorem scalar_add (K : Size) (core : Core T)
    (big : primeP ≤ x) (early : p+2 ≤ x) (price : frameSize x ≤ r) (fit : r ≤ actionDepth)
    (high : primeP ≤ s) (low : E s ≤ w) (endAt : w ≤ r)
    (ht : loss x ≤ τ) (ht1 : τ ≤ 1) (hd : loss x ≤ δ) (hd1 : δ ≤ 1) (hη : loss r ≤ η)
    (nz : h ≠ 0) (lin : isSection h) (dir : h ∈ opSet omegaK x)
    (nn : 0 ≤ ρ) (pr : ρ ≤ workPrecision τ δ (starRate x) η)
    (inp : Family T f (scalarsAt (dilation z) s w (H 0 K r)) ρ)
    (hg : UnitVector T g)
    (dg : Across T g (Row.motion h) (sites r) (loss r) (H 0 K r) (2*workError τ δ (starRate x) η)) :
    ∃ b, r ≤ b ∧ K b ≤ H 0 K r ∧ ∃ y : ↥(sites s) → T.Point → ℝ,
      Family T y (Signed.targets (Row.motion h) (dilation z) (sites s) (loss w) (K b) b) η ∧
      mass T.wt (missed T p f g y τ δ) < δ := by
  have xr := (frame_le x).trans price
  have hr := big.trans xr
  have rp := primeP_prime.pos.trans_le hr
  have inv := WordEst.inv_mono (p100 big) xr
  have wd := low.trans endAt
  have sr := (E.grows s).trans wd
  have wp := high.trans ((E.grows _).trans low)
  have ax : Signed.Scales (Row.motion h) (dilation z) :=
    ⟨Alignment.shift0 _,Row.motion_add _,fun u v =>
      mul_inv_eq_iff_eq_mul.mp (TwoCenter.conj_motion z h u v)⟩
  have ap := (pos big).trans_le ht
  have dp := (pos big).trans_le hd
  have zz := star_ge x
  have ex : TranslationExclusion T (fun i => Cert (plane p) (T.colors i))
      ((starScalars x).image (Row.motion h)) (exclusionLoss τ δ) (starRate x) :=
    Row.regular_linear T (loss_bounds ap ht1 dp hd1) ((p100 big).trans zz)
      (loss_inverse big ht hd) nz lin (opSet_mono _ zz dir)
      ((plane_depth p).trans (opSet_mono _ (early.trans zz))) (plane_linear p) core.tests
      core.expand (price.trans fit) _ (fun _ a => a)
  have m : Signed.Moves T g (placeShifts (Row.motion h) (sites r) (H 0 K r) r)
      (2*workError τ δ (starRate x) η) := by
    intro v hv
    obtain ⟨a,ha,win,rfl⟩ := (placeShifts_mem _ _).mp hv
    exact dg a (Signed.mem_addWin.mpr ⟨ha,win⟩)
  obtain ⟨b,rb,kb,y,out⟩ := Positive.adaptive_first K (million hr) hr
    ((sites_card high).trans wd) rp le_rfl (sites_mono sr)
    (fun v hv => ((sites_fin _ _).mp hv).trans (P.grows _)) (WordEst.inv_mono (p100 wp) endAt) ax
    (inv.trans ht) ht1 (inv.trans hd) hd1
    ((WordEst.inv_mono (p100 (frame_big big)) price).trans (star_precision big)) hη
    (fun a ha => opSet_mono _ price (star_small big a ha)) ex (raise_bound inp nn pr)
    hg.finite hg.nn hg.norm m
  exact ⟨b,rb,kb,y,Positive.family_of_signed T out,Positive.carry_any T out⟩

#print axioms scalar_add
end ConcreteF.Windows.Regular
