import JointCombine

/-!
# A two-center average with unrestricted second input

The average retains every short second dilation of absolute value at
most two at all chosen places. A multiplier in this larger window can
therefore move a translation into the small additive window.
-/
open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.TriEnergy.Common
open ConcreteF.TriEnergy.Signed ConcreteF.JointWindow
open ConcreteF.TwoCenter (slow_step projected_move)
open RationalSections.Localization (placeNorm)
noncomputable section
namespace ConcreteF.ObliqueMixed
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {β τ η v e : ℝ} {T : Table Ground} {S : Places} {d J j : ℕ}
    {U : Ground → Posn Ground} {D D' : Groundˣ → Posn Ground}
    {f g b : T.Point → ℝ} {r z : Groundˣ} {t : Ground}

def Wide (T : Table Ground) (b : T.Point → ℝ) (D' : Groundˣ → Posn Ground)
    (S : Places) (d : ℕ) (η : ℝ) :=
  ∀ r : Groundˣ, RatFunc.C r.val ∈ opSet omegaK d → window S 2 r.val →
    rootNorm T (shift T (D' r) b-b) ≤ η

theorem Wide.near (h : Wide T b D' S d η) (hv : v ≤ 1) :
    Near T b D' S v d η := by
  intro r hr
  obtain ⟨m,w⟩ := atMul.mp hr
  apply h r m
  intro a ha
  have g := (placeNorm a).add_le (r.val-1) 1
  rw [sub_add_cancel,map_one] at g
  linarith only [g,w a ha,hv]

theorem conj_pool (p : Pair U D D')
    (mr : RatFunc.C r.val ∈ opSet omegaK (cost d j+2)) (mw : window S 2 r.val)
    {x : Posn Ground} (hx : x ∈ pool S v d J j U) :
    D' r * x * (D' r)⁻¹ ∈ pool S v d J (j+1) U := by
  obtain ⟨u,hu,w,rfl⟩ := atPool.mp hx
  refine atPool.mpr ⟨r.val*u,?_,?_,(p.conj _ _).symm⟩
  · rw [map_mul]
    exact opSet_mono _ (by unfold JointWindow.cost; omega) (opSet_mul mr (opSet_mono _ (by omega) hu))
  intro a h
  rw [span_step,map_mul]
  exact mul_le_mul (mw a h) (w a h) ((placeNorm a).nonneg _) (by norm_num)

theorem average (p : Pair U D D') (hv : 0 < v)
    (he : 0 < e) (he1 : e ≤ 1) (pay : 1 < (J:ℝ)*e^2)
    (hg : UnitVector T g)
    (dg : ∀ r : Groundˣ, RatFunc.C r.val ∈ opSet omegaK (cost d J) →
      rootNorm T (shift T (D' r) g-g) ≤ e^2) :
    ∃ j < J, ∃ q : ↥(pool S v d J j U) → ℝ, IsLaw q ∧
      let b := avgShift T q Subtype.val g
      (∀ s ∈ pool S v d J j U, rootNorm T (shift T s b-b) ≤ 4*e) ∧
      Wide T b D' S (cost d j+2) (4*e) := by
  choose q law least using fun j => make_minimum T (pool_one p hv S d J j) hg.finite
  let B (j : ℕ) := avgShift T (q j) Subtype.val g
  have unit (j : ℕ) : UnitVector T (B j) := hg.avg (law j) _
  obtain ⟨j,hj,drop⟩ := slow_step (fun j => sqNorm T (B j))
    (fun _ => sqNorm_nn T _) (by rw [←rootNorm_sq]
                                 exact pow_le_one₀ (rootNorm_nn _ _) (unit _).norm) pay
  let C := pool S v d J j U
  let z := B (j+1)
  have proj : Minimum T (pool S v d J (j+1) U) g z := least (j+1)
  have inc (s : ↥C) : s.val ∈ pool S v d J (j+1) U := by
    simpa only [one_mul] using pool_add p (pool_one p hv S d J j) s.property
  have base := proj.project (law j) Subtype.val inc
  have bfin := (unit j).finite
  have zfin := (unit (j+1)).finite
  refine ⟨j,hj,q j,law j,?_,?_⟩
  · intro s hs
    have m : sqNorm T (shift T s (B j)-z) ≤ sqNorm T (shift T s (B j)) - sqNorm T z := by
      unfold B
      rw [shift_avg]
      exact proj.project (law j) _ (fun i => pool_add p hs i.property)
    apply projected_move T he he1 bfin zfin (bfin.shift s) (unit j).norm s base m drop
    rw [sub_self,rootNorm_zero]
    exact sq_nonneg _
  intro r mr mw
  let a := fun i : ↥C => D' r * i.val * (D' r)⁻¹
  have fit (i) : a i ∈ pool S v d J (j+1) U := conj_pool p mr mw i.property
  have y := finiteVec_avgShift T (q j) a hg.finite
  have m := proj.project (law j) a fit
  have dr := dg r (opSet_mono _ (allowance d hj) mr)
  exact projected_move T he he1 bfin zfin y (unit j).norm _ base m drop
    ((conjugate_error T (law j) Subtype.val hg.finite _).trans dr)

structure Strong (T : Table Ground) (U : Ground → Posn Ground) (D' : Groundˣ → Posn Ground)
    (S : Places) (v β τ η : ℝ) (d : ℕ) (f g b : T.Point → ℝ) : Prop
    extends JointWindow.Combined T U D' S v β τ η d f g b where
  wide : Wide T b D' S d η

theorem combine (p : Pair U D D') (hp : Valid β τ η) (hs : S.Nonempty)
    (h0 : 0 < v) (h1 : v ≤ 1) (hf : UnitVector T f) (hg : UnitVector T g)
    (df : Near T f D S v (budget β τ η d) (input β τ η))
    (dg : ∀ r : Groundˣ, RatFunc.C r.val ∈ opSet omegaK (budget β τ η d) →
      rootNorm T (shift T (D' r) g-g) ≤ input β τ η) :
    ∃ b : T.Point → ℝ, Strong T U D' S v β τ η d f g b := by
  obtain ⟨j,hj,q,law,ds,dm⟩ :=
    ObliqueMixed.average (d:=d) (S:=S) p h0 hp.step_pos hp.step_unit hp.enough hg dg
  let P := pool S v d (steps β τ η) j U
  let b := avgShift T q Subtype.val g
  have cut := allowance d hj
  have sx : (step β τ η)^2 ≤ 4*step β τ η :=
    (pow_le_of_le_one hp.step_pos.le hp.step_unit (by decide : (2:ℕ) ≠ 0)).trans
      (by linarith only [hp.step_pos])
  have fx := df.weaken (Finset.Subset.refl _) le_rfl cut sx
  have gx : Near T g D' S v (cost d j+2) (4*step β τ η) :=
    fun u hu => (dg u (opSet_mono _ cut (atMul.mp hu).1)).trans sx
  have mx := dm.near h1
  choose r mr eq using fun i : ↥P => pool_ratio p hs h0 h1 hj.le i.property
  have mf : ∀ i, (D (r i))⁻¹ * D' (r i) = 1 * (i : ↥P).val :=
    fun i => (eq i).trans (one_mul _).symm
  have cov := two_centers T law Subtype.val (fun i => D (r i)) (fun i => D' (r i)) 1
    mf hf.finite hg.finite hf.nn hg.nn hf.norm hg.norm hp.positive hp.factor_pos
    (fun i => fx _ (mr i)) (fun i => gx _ (mr i))
    (fun i => mx _ (mr i)) (fun i => ds _ i.property)
  have wide : Wide T b D' S d η := by
    intro u mu wu
    exact (dm u (opSet_mono _ (by unfold JointWindow.cost; omega) mu) wu).trans hp.step_move
  refine ⟨b,⟨hg.avg law _,cov.trans_lt hp.clip,wide.near ((inner_le h0 _).trans h1),?_,?_⟩,wide⟩
  · intro z hz
    have inc := small_test (S := S) (d := d) (U := U) h0 (steps β τ η) j
    exact (ds _ (inc (Finset.mem_image_of_mem _ hz))).trans hp.step_move
  intro L comm
  apply retained law hg
  intro u hu
  obtain ⟨s,_,_,rfl⟩ := atPool.mp hu
  exact comm s

theorem Strong.contract (h : Strong T U D' S v β τ η d f g b) (p : Pair U D D')
    (mz : RatFunc.C z.val ∈ opSet omegaK d) (wz : window S 2 z.val)
    (hit : z.val*t ∈ addWin S (shrink β τ η v) d) :
    rootNorm T (shift T (U t) b-b) ≤ 3*η := by
  have rel := mul_inv_eq_iff_eq_mul.mp (p.conj z t)
  refine (shift_contraction T h.unit.finite rel).trans ?_
  linarith only [h.wide z mz wz,h.translate _ hit]

theorem Strong.mixed (h : Strong T U D' S v β τ η d f g b) (p : Pair U D D')
    (mr : RatFunc.C r.val ∈ opSet omegaK d) (wr : window S 2 r.val)
    (mz : RatFunc.C z.val ∈ opSet omegaK d) (wz : window S 2 z.val)
    (hit : z.val*t ∈ addWin S (shrink β τ η v) d) :
    rootNorm T (shift T (U t * D' r) b-b) ≤ 4*η := by
  refine (shift_product_drift T h.unit.finite _ _).trans ?_
  exact (add_le_add (h.contract p mz wz hit) (h.wide r mr wr)).trans_eq (by ring)

#print axioms ObliqueMixed.average
#print axioms ObliqueMixed.combine
#print axioms Strong.contract
#print axioms Strong.mixed
end ConcreteF.ObliqueMixed
