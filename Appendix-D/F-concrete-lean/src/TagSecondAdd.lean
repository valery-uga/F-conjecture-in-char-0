import TagRootBranch

/-! The second localized direction keeps the same constant-motion tests. -/
open scoped Classical
open RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.Physical ConcreteF.Motions ConcreteF.TriEnergy
open ConcreteF.TriEnergy.Residual.FixedField
open ConcreteF.TriEnergy.Signed (atCore workPrecision workError)
open ConcreteF.JointWindow (UnitVector Across)
open ConcreteF.TwoCenter (dilation)
open ConcreteF.LinearChild (loss pos top)
open ExplicitCurve (H E P Size)
noncomputable section
namespace ConcreteF.Windows.Regular
set_option maxHeartbeats 1150000
set_option maxRecDepth 4800
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {T : Table Ground} {p x r s w : ℕ} {τ δ η ρ : ℝ}
  {f : ↥(sites s) → T.Point → ℝ} {g : T.Point → ℝ} {h z : RatFunc Ground}

theorem scalar_second (K : Size) (core : Core T)
    (big : primeP ≤ x) (early : p+2 ≤ x) (price : frameSize x ≤ r) (fit : r ≤ actionDepth)
    (high : primeP ≤ s) (low : E s ≤ w) (endAt : w ≤ r)
    (ht : loss x ≤ τ) (ht1 : τ ≤ 1) (hd : loss x ≤ δ) (hd1 : δ ≤ 1) (hη : loss r ≤ η)
    (nn : 0 ≤ ρ) (pr : ρ ≤ workPrecision τ δ (starRate x) η)
    (inp : Positive.Family T f (Signed.targets (Row.motion 1) (dilation z) (sites s)
      (loss w) (H 0 K r) w) ρ)
    (hg : UnitVector T g)
    (dg : Across T g (Row.motion h) (sites r) (loss r) (H 0 K r) (2*workError τ δ (starRate x) η)) :
    ∃ b, r ≤ b ∧ K b ≤ H 0 K r ∧ ∃ y : ↥(sites s) → T.Point → ℝ,
      placed T h s (K b) b η y ∧ placed T 1 s (K b) b η y ∧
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
  have ex := regular_exclusion big ht ht1 hd hd1 ((plane_depth p).trans (opSet_mono _ early))
    (plane_linear p) core.tests core.size (price.trans fit)
    (F := fun i => Cert (plane p) (T.colors i)) (fun _ a => a)
  have eq : Signed.moveConst = Row.motion (1:RatFunc Ground) := by
    funext a
    simp [Signed.moveConst,Row.motion]
  rw [eq] at ex
  have m : Signed.Moves T g (placeShifts (Row.motion h) (sites r) (H 0 K r) r)
      (2*workError τ δ (starRate x) η) := by
    intro v hv
    obtain ⟨a,ha,win,rfl⟩ := (placeShifts_mem _ _).mp hv
    exact dg a (Signed.mem_addWin.mpr ⟨ha,win⟩)
  have err := (WordEst.inv_mono (p100 (frame_big big)) price).trans (star_precision big)
  obtain ⟨b,rb,kb,y,out,keep⟩ := Positive.adaptive_carry K (million hr) hr
    ((sites_card high).trans wd) rp le_rfl (sites_mono sr)
    (fun v hv => ((sites_fin _ _).mp hv).trans (P.grows _)) (WordEst.inv_mono (p100 wp) endAt) ax
    (inv.trans ht) ht1 (inv.trans hd) hd1 err hη
    (fun a ha => opSet_mono _ price (star_small big a ha)) ex
    (Positive.Family.relax T inp nn pr (fun _ => Finset.subset_union_right))
    hg.finite hg.nn hg.norm m (JointWindow.shift_commute _ _) (Alignment.shift0 _)
    (Row.motion_add _) (primeP_prime.pos.trans_le wp) endAt
    (Positive.Family.relax T inp nn pr (fun _ => Finset.subset_union_left))
  have small := (pos hr).trans_le hη
  have up := separationError_pos (Signed.level_bounds ap ht1 dp hd1).1
    (by positivity : 0 < δ/10^6) ((pos hr).trans_le err)
  obtain ⟨rt,a,b',_,sm,_⟩ := Signed.cut_rates ap ht1 dp hd1 up small
  have l : workPrecision τ δ (starRate x) η ≤ η :=
    sm.trans (by nlinarith only [a,b',rt.final])
  exact ⟨b,rb,kb,y,Positive.Family.relax T (Positive.family_of_signed T out) small.le le_rfl
    (fun _ => Finset.subset_union_left),Positive.Family.relax T keep (nn.trans pr) l
    (fun _ => Signed.add_mono _ _ le_rfl (primeP_prime.pos.trans_le wp) (endAt.trans rb)),
    Positive.carry_any T out⟩

#print axioms scalar_second
end ConcreteF.Windows.Regular
