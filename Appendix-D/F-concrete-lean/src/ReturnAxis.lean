import StarTriple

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

theorem extend_axis (K : Size) (core : Core T)
    {D : Groundˣ → Posn Ground} {act : Ground → Posn Ground}
    (ax : Signed.Scales act D) (comm : ∀ u v, Commute (Row.motion z u) (act v))
    (nz : z ≠ 0) (lin : isSection z) (dir : z ∈ opSet omegaK x)
    (big : primeP ≤ x) (early : p+2 ≤ x) (price : frameSize x ≤ r) (fit : r ≤ actionDepth)
    (high : primeP ≤ s) (low : E s ≤ w) (endAt : w ≤ r)
    (ht : loss x ≤ τ) (ht1 : τ ≤ 1) (hd : loss x ≤ δ) (hd1 : δ ≤ 1) (hη : loss r ≤ η)
    (nn : 0 ≤ ρ) (pr : ρ ≤ workPrecision τ δ (starRate x) η)
    (inp : Positive.Family T f (Signed.targets (Row.motion z) D (sites s)
      (loss w) (H 0 K r) w) ρ)
    (hg : UnitVector T g)
    (dg : Across T g act (sites r) (loss r) (H 0 K r) (2*workError τ δ (starRate x) η)) :
    ∃ b, r ≤ b ∧ K b ≤ H 0 K r ∧ ∃ y : ↥(sites s) → T.Point → ℝ,
      Positive.Family T y (Signed.targets act D (sites s) (loss b) (K b) b) η ∧
      placed T z s (K b) b η y ∧
      mass T.wt (missed T p f g y τ δ) < δ := by
  have xr := (frame_le x).trans price
  have hr := big.trans xr
  have rp := primeP_prime.pos.trans_le hr
  have inv := WordEst.inv_mono (p100 big) xr
  have wd := low.trans endAt
  have sr := (E.grows s).trans wd
  have wp := high.trans ((E.grows _).trans low)
  have ap := (pos big).trans_le ht
  have dp := (pos big).trans_le hd
  have ex : TranslationExclusion T (fun i => Cert (plane p) (T.colors i))
      ((starScalars x).image (Row.motion z)) (exclusionLoss τ δ) (starRate x) :=
    Row.regular_linear T (loss_bounds ap ht1 dp hd1) ((p100 big).trans (star_ge x))
      (loss_inverse big ht hd) nz lin (opSet_mono _ (star_ge _) dir)
      ((plane_depth p).trans (opSet_mono _ (early.trans (star_ge x)))) (plane_linear p) core.tests
      core.expand (price.trans fit) _ (fun _ a => a)
  have m : Signed.Moves T g (placeShifts act (sites r) (H 0 K r) r)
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
    hg.finite hg.nn hg.norm m comm (Alignment.shift0 _)
    (Row.motion_add _) (primeP_prime.pos.trans_le wp) endAt
    (Positive.Family.relax T inp nn pr (fun _ => Finset.subset_union_left))
  have small := (pos hr).trans_le hη
  have up := separationError_pos (Signed.level_bounds ap ht1 dp hd1).1
    (by positivity : 0 < δ/10^6) ((pos hr).trans_le err)
  obtain ⟨rt,a,b',_,sm,_⟩ := Signed.cut_rates ap ht1 dp hd1 up small
  have l : workPrecision τ δ (starRate x) η ≤ η :=
    sm.trans (by nlinarith only [a,b',rt.final])
  exact ⟨b,rb,kb,y,Positive.Family.relax T (Positive.family_of_signed T out) small.le le_rfl
    (fun i => Finset.union_subset_union (Finset.Subset.refl _) (by
      intro u hu
      obtain ⟨r,m,win,rfl⟩ := Signed.extMul_mem.mp hu
      exact Signed.extMul_mem.mpr ⟨_,m,fun v hv =>
        (win v hv).trans (WordEst.inv_mono (p100 wp) (endAt.trans rb)),rfl⟩)),
    Positive.Family.relax T keep (nn.trans pr) l
    (fun _ => Signed.add_mono _ _ le_rfl (primeP_prime.pos.trans_le wp) (endAt.trans rb)),
    Positive.carry_any T out⟩

#print axioms extend_axis
end ConcreteF.Windows.Regular
