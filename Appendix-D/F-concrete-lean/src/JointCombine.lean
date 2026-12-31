import JointBudget

/-!
# Two-center operation preserving the local windows

One application gains a translation witness while retaining the second
dilation and all previously tested commuting actions. All sizes and
tolerances are specified before the averaging coefficients are chosen.
-/
open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.TriEnergy.Signed
noncomputable section
namespace ConcreteF.JointWindow

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
variable {β τ η v : ℝ} {T : Table Ground} {S : Places} {d : ℕ}
    {U : Ground → Posn Ground} {D D' : Groundˣ → Posn Ground}
    {f g : T.Point → ℝ}

structure Combined (T : Table Ground) (U : Ground → Posn Ground) (D' : Groundˣ → Posn Ground)
    (S : Places) (v β τ η : ℝ) (d : ℕ) (f g b : T.Point → ℝ) : Prop where
  unit : UnitVector T b
  covered : mass T.wt (clipEvent T f g b τ (factor β τ)) < β
  dilate : Near T b D' S (shrink β τ η v) d η
  translate : Across T b U S (shrink β τ η v) d η
  retain : ∀ q : Posn Ground, (∀ z, Commute q (U z)) →
    rootNorm T (shift T q b-b) ≤ rootNorm T (shift T q g-g)

theorem combine (p : Pair U D D') (hp : Valid β τ η) (hs : S.Nonempty)
    (h0 : 0 < v) (h1 : v ≤ 1) (hf : UnitVector T f) (hg : UnitVector T g)
    (df : Near T f D S v (budget β τ η d) (input β τ η))
    (dg : Near T g D' S v (budget β τ η d) (input β τ η)) :
    ∃ b : T.Point → ℝ, Combined T U D' S v β τ η d f g b := by
  obtain ⟨j,hj,q,law,ds,dm⟩ := average (d:=d) p h0 h1 hp.step_pos hp.step_unit hp.enough hg dg
  let P := pool S v d (steps β τ η) j U
  let b := avgShift T q Subtype.val g
  have cut := allowance d hj
  have sx : (step β τ η)^2 ≤ 4*step β τ η :=
    (pow_le_of_le_one hp.step_pos.le hp.step_unit (by decide : (2:ℕ) ≠ 0)).trans
      (by linarith only [hp.step_pos])
  have fx := df.weaken (Finset.Subset.refl _) le_rfl cut sx
  have gx := dg.weaken (Finset.Subset.refl _) le_rfl cut sx
  choose r mr eq using fun i : ↥P => pool_ratio p hs h0 h1 hj.le i.property
  have mf : ∀ i, (D (r i))⁻¹ * D' (r i) = 1 * (i : ↥P).val :=
    fun i => (eq i).trans (one_mul _).symm
  have cov := two_centers T law Subtype.val (fun i => D (r i)) (fun i => D' (r i)) 1
    mf hf.finite hg.finite hf.nn hg.nn hf.norm hg.norm hp.positive hp.factor_pos
    (fun i => fx _ (mr i)) (fun i => gx _ (mr i))
    (fun i => dm _ (mr i)) (fun i => ds _ i.property)
  refine ⟨b,hg.avg law _,cov.trans_lt hp.clip,?_,?_,?_⟩
  · exact fun u hu => (dm u (small_mult h0 (steps β τ η) j hu)).trans hp.step_move
  · intro z hz
    have inc := small_test (S := S) (d := d) (U := U) h0 (steps β τ η) j
    exact (ds _ (inc (Finset.mem_image_of_mem _ hz))).trans hp.step_move
  intro L comm
  apply retained law hg
  intro t ht
  obtain ⟨s,_,_,rfl⟩ := atPool.mp ht
  exact comm s

theorem Combined.keep {A : Ground → Posn Ground} {b : T.Point → ℝ}
    (c : Combined T U D' S v β τ η d f g b) (comm : ∀ y z, Commute (A y) (U z))
    {w e : ℝ} {n : ℕ} (prev : Across T g A S w n e) :
    Across T b A S w n e := fun x h => (c.retain _ (comm x)).trans (prev x h)

theorem point_pair (x h : RatFunc Ground) :
    Pair (Row.motion h) (TwoCenter.dilation x) (TwoCenter.dilation (x+h)) := by
  refine ⟨?_,Row.motion_add h,TwoCenter.conj_motion (x+h) h,?_⟩
  · ext1 r
    simp [Row.motion]
  intro r s e
  have u := TwoCenter.change_center x h r 0 s (by rw [zero_add]; exact e)
  have z : Row.motion h 0 = 1 := by ext1 t; simp [Row.motion]
  rwa [z,one_mul] at u

#print axioms combine
#print axioms Combined.keep
#print axioms point_pair
end ConcreteF.JointWindow
