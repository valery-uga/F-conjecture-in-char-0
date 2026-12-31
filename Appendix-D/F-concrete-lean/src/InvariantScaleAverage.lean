import RegularRates
import ResidualRates

/-! # A translation average for one contracting dilation -/
open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.TriEnergy.Common
open ConcreteF.TriEnergy.Signed ConcreteF.JointWindow
open ConcreteF.TwoCenter (slow_step projected_move)
open RationalSections.Localization (placeNorm)
noncomputable section
namespace ConcreteF.Windows.Invariant
set_option maxHeartbeats 1100000
set_option maxRecDepth 4500

variable {S : Places} {v e : ℝ} {d J j : ℕ}
    {U : Ground → Posn Ground} {D : Groundˣ → Posn Ground}
    {T : Table Ground} {f g : T.Point → ℝ} {r : Groundˣ}

theorem one_pool (p : Signed.Scales U D) (hv : 0 < v) (S : Places) (d J j : ℕ) :
    1 ∈ pool S v d J j U := by
  refine atPool.mpr ⟨0,by rw [map_zero]; exact opSet_zero _ _,?_,p.zero⟩
  intro a _
  rw [map_zero]
  exact ((inner_pos hv J).trans_le (span_low hv J j)).le

theorem add_pool (p : Signed.Scales U D) {s t : Posn Ground}
    (hs : s ∈ pool S v d J j U) (ht : t ∈ pool S v d J j U) :
    s*t ∈ pool S v d J (j+1) U := by
  obtain ⟨x,hx,w,rfl⟩ := atPool.mp hs
  obtain ⟨y,hy,z,rfl⟩ := atPool.mp ht
  refine atPool.mpr ⟨x+y,?_,?_,p.add _ _⟩
  · rw [map_add]
    exact opSet_mono _ (by unfold JointWindow.cost; omega) (opSet_add hx hy)
  intro a h
  rw [span_step,two_mul]
  exact ((placeNorm a).add_le _ _).trans (add_le_add (w a h) (z a h))

theorem conj_pool (p : Signed.Scales U D)
    (mr : RatFunc.C r.val ∈ opSet omegaK d) (mw : window S 1 r.val)
    {t : Posn Ground} (ht : t ∈ pool S v d J j U) :
    D r * t * (D r)⁻¹ ∈ pool S v d J (j+1) U := by
  obtain ⟨x,hx,w,rfl⟩ := atPool.mp ht
  refine atPool.mpr ⟨r.val*x,?_,?_,by rw [p.scale,mul_inv_cancel_right]⟩
  · rw [map_mul]
    exact opSet_mono _ (by unfold JointWindow.cost; omega) (opSet_mul (opSet_mono _ (Nat.le_add_right d _) mr) hx)
  intro a h
  rw [span_step,map_mul]
  exact mul_le_mul ((mw a h).trans one_le_two) (w a h) ((placeNorm a).nonneg _) (by norm_num)

theorem average_one (p : Signed.Scales U D) (hv : 0 < v)
    (he : 0 < e) (he1 : e ≤ 1) (pay : 1 < (J:ℝ)*e^2)
    (hf : UnitVector T f) (mr : RatFunc.C r.val ∈ opSet omegaK d)
    (mw : window S 1 r.val)
    (df : rootNorm T (shift T (D r) f-f) ≤ e^2) :
    ∃ j < J, ∃ q : ↥(pool S v d J j U) → ℝ, IsLaw q ∧
      let b := avgShift T q Subtype.val f
      (∀ s ∈ pool S v d J j U, rootNorm T (shift T s b-b) ≤ 4*e) ∧
      rootNorm T (shift T (D r) b-b) ≤ 4*e := by
  choose q law least using fun j => make_minimum T (one_pool p hv S d J j) hf.finite
  let B (j : ℕ) := avgShift T (q j) Subtype.val f
  have unit (j : ℕ) : UnitVector T (B j) := hf.avg (law j) _
  obtain ⟨j,hj,drop⟩ := slow_step (fun j => sqNorm T (B j))
    (fun _ => sqNorm_nn T _) (by rw [←rootNorm_sq]
                                 exact pow_le_one₀ (rootNorm_nn _ _) (unit _).norm) pay
  let C := pool S v d J j U
  let z := B (j+1)
  have proj : Minimum T (pool S v d J (j+1) U) f z := least (j+1)
  have inc (s : ↥C) : s.val ∈ pool S v d J (j+1) U := by
    simpa only [one_mul] using add_pool p (one_pool p hv S d J j) s.property
  have base := proj.project (law j) Subtype.val inc
  have bfin := (unit j).finite
  have zfin := (unit (j+1)).finite
  refine ⟨j,hj,q j,law j,?_,?_⟩
  · intro s hs
    have m : sqNorm T (shift T s (B j)-z) ≤ sqNorm T (shift T s (B j)) - sqNorm T z := by
      unfold B
      rw [shift_avg]
      exact proj.project (law j) _ (fun i => add_pool p hs i.property)
    apply projected_move T he he1 bfin zfin (bfin.shift s) (unit j).norm s base m drop
    rw [sub_self,rootNorm_zero]
    exact sq_nonneg _
  let a := fun i : ↥C => D r * i.val * (D r)⁻¹
  have fit (i) : a i ∈ pool S v d J (j+1) U := conj_pool p mr mw i.property
  have y := finiteVec_avgShift T (q j) a hf.finite
  have m := proj.project (law j) a fit
  exact projected_move T he he1 bfin zfin y (unit j).norm _ base m drop
    ((conjugate_error T (law j) Subtype.val hf.finite _).trans df)

variable {δ τ L η : ℝ} {F : T.Active → Prop} {C : Finset Ground}

theorem contracted (p : Signed.Scales U D) (hv : 0 < v)
    (he : 0 < e) (he1 : e ≤ 1) (pay : 1 < (J:ℝ)*e^2)
    (ht : 0 < τ) (ht1 : τ ≤ 1) (hd : 0 < δ)
    (hL : 1 ≤ L) (many : 16 ≤ L*δ*τ^2) (small : 64*(1+L)*(4*e) ≤ δ*τ^2)
    (ex : TranslationExclusion T F (C.image U) ((δ/4)*(τ/(2*L))^2) η)
    (rate : 12*e ≤ η)
    (hf : UnitVector T f) (hg : UnitVector T g)
    (mr : RatFunc.C r.val ∈ opSet omegaK d) (mw : window S 1 r.val)
    (hit : ∀ s ∈ C, r.val*s ∈ addWin S (inner v J) d)
    (df : rootNorm T (shift T (D r) f-f) ≤ e^2)
    (dg : Across T g U S v (JointWindow.cost d J) e) :
    mass T.wt (fun i => F i ∧ τ ≤ f (row T T.core i) ∧ τ ≤ g (row T T.core i)) ≤ δ := by
  obtain ⟨j,hj,q,law,move,scale⟩ := average_one p hv he he1 pay hf mr mw df
  let w := avgShift T q Subtype.val f
  have unit : UnitVector T w := hf.avg law _
  have drift : ∀ s ∈ C.image U, rootNorm T (shift T s w-w) ≤ η := by
    intro t ht
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp ht
    have mem := small_test (U := U) hv J j (Finset.mem_image_of_mem U (hit s hs))
    refine (shift_contraction T unit.finite (p.scale r s)).trans ?_
    linarith only [scale,move _ mem,rate]
  have pos : 0 < 2*L := by linarith
  have top : τ/(2*L) ≤ 1 := (div_le_iff₀ pos).mpr (by linarith)
  have high := exclusion_high T ex unit.finite unit.nn unit.norm (div_pos ht pos) top drift
  have mv (s : ↥(pool S v d J j U)) : rootNorm T (shift T s.val g-g) ≤ 4*e := by
    obtain ⟨x,hx,win,eq⟩ := atPool.mp s.property
    rw [← eq]
    apply le_trans _ (show e ≤ 4*e by linarith only [he])
    exact dg x (mem_addWin.mpr ⟨opSet_mono _ (by unfold JointWindow.cost; omega) hx,fun a h =>
      (win a h).trans ((span_hi hv hj.le).trans (by linarith))⟩)
  have low := clip_bound T law Subtype.val hf.finite hg.finite hf.nn hg.nn hf.norm hg.norm
    ht hL (by positivity : 0 ≤ 4*e) mv (fun s => move _ s.property)
  have inc (i : T.Active) (hi : F i ∧ τ ≤ f (row T T.core i) ∧ τ ≤ g (row T T.core i)) :
      clipEvent T f g w τ L i ∨ (F i ∧ τ/(2*L) ≤ w (row T T.core i)) := by
    rcases lt_or_ge (w (row T T.core i)) (τ/(2*L)) with t|t
    · exact Or.inl ⟨hi.2.1,hi.2.2,t⟩
    exact Or.inr ⟨hi.1,t⟩
  exact (mass_mono T.wt_nn inc).trans ((mass_union_le T.wt_nn _ _).trans
    ((add_le_add low high.le).trans (clip_separation_budget ht hL hd many small).le))

#print axioms average_one
#print axioms contracted
end ConcreteF.Windows.Invariant
