import JointCombine

/-!
# Combining two commuting shifts in a finite window

The average of the second vector is taken over the first shift
direction. All the translating elements belong to the first input
window. The second drift is retained exactly by commutation.
-/
open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.TriEnergy.Common
open ConcreteF.TriEnergy.Signed (Places addWin)
open ConcreteF.TwoCenter (slow_step projected_move)
noncomputable section
namespace ConcreteF.JointWindow
set_option maxHeartbeats 1000000
set_option maxRecDepth 4500

variable {S : Places} {β τ η v e : ℝ} {d J : ℕ}
    {T : Table Ground} {f g : T.Point → ℝ} {h l : RatFunc Ground}

theorem average_add (T : Table Ground) (h : RatFunc Ground)
    (S : Places) (hv : 0 < v) (d : ℕ) (he : 0 < e) (he1 : e ≤ 1)
    (pay : 1 < (J:ℝ)*e^2) {g : T.Point → ℝ} (hg : UnitVector T g) :
    ∃ j < J, ∃ q : ↥(pool S v d J j (Row.motion h)) → ℝ, IsLaw q ∧
      let b := avgShift T q Subtype.val g
      ∀ s ∈ pool S v d J j (Row.motion h), rootNorm T (shift T s b-b) ≤ 4*e := by
  have p := point_pair 0 h
  choose q law least using fun j => make_minimum T (pool_one p hv S d J j) hg.finite
  let B (j : ℕ) := avgShift T (q j) Subtype.val g
  have unit (j : ℕ) : UnitVector T (B j) := hg.avg (law j) _
  obtain ⟨j,hj,drop⟩ := slow_step (fun j => sqNorm T (B j))
    (fun _ => sqNorm_nn T _) (by rw [← rootNorm_sq]
                                 exact pow_le_one₀ (rootNorm_nn _ _) (unit _).norm) pay
  let C := pool S v d J j (Row.motion h)
  let z := B (j+1)
  have proj : Minimum T (pool S v d J (j+1) (Row.motion h)) g z := least (j+1)
  have inc (s : ↥C) : s.val ∈ pool S v d J (j+1) (Row.motion h) := by
    simpa only [one_mul] using pool_add p (pool_one p hv S d J j) s.property
  have base := proj.project (law j) Subtype.val inc
  refine ⟨j,hj,q j,law j,?_⟩
  intro _b s hs
  have m : sqNorm T (shift T s (B j)-z) ≤ sqNorm T (shift T s (B j)) - sqNorm T z := by
    unfold B
    rw [shift_avg]
    exact proj.project (law j) _ (fun i => pool_add p hs i.property)
  have bfin := (unit j).finite
  apply projected_move T he he1 bfin (unit (j+1)).finite (bfin.shift s) (unit j).norm s base m drop
  rw [sub_self,rootNorm_zero]
  exact sq_nonneg _

theorem plus (h l : RatFunc Ground) (r : Ground) :
    Row.motion (h+l) r = Row.motion h r * Row.motion l r := by
  rw [Row.motion,Row.motion,Row.motion,mul_add,Motions.translation_add]

theorem shift_commute (h l : RatFunc Ground) (r s : Ground) :
    Commute (Row.motion h r) (Row.motion l s) := by
  change _ * _ = _ * _
  rw [Row.motion,Row.motion,←Motions.translation_add,←Motions.translation_add,add_comm]

theorem Valid.add_cost (p : Valid β τ η) :
    2/τ^2*((factor β τ)⁻¹+(1+factor β τ)*(4*step β τ η)) < β := by
  have n := p.step_pos
  have t := inv_le_one_of_one_le₀ p.lower
  have z := (inv_pos.mpr p.factor_pos).le
  have b : (factor β τ)⁻¹ ≤ Real.sqrt ((factor β τ)⁻¹ + 4*step β τ η) := by
    rw [Real.le_sqrt z (by positivity)]
    exact (pow_le_of_le_one z t (by decide : (2:ℕ) ≠ 0)).trans (by linarith)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (add_le_add b
    (mul_le_mul_of_nonneg_right (by linarith : 1+factor β τ ≤ 2+factor β τ) (by positivity)))
      (by positivity)) p.clip

theorem sum_directions (p : Valid β τ η) (hv : 0 < v)
    (hf : UnitVector T f) (hg : UnitVector T g)
    (df : Across T f (Row.motion h) S v (budget β τ η d) (4*step β τ η))
    (dg : Across T g (Row.motion l) S v (budget β τ η d) (4*step β τ η)) :
    ∃ b : T.Point → ℝ, UnitVector T b ∧
      mass T.wt (clipEvent T g f b τ (factor β τ)) < β ∧
      Across T b (Row.motion (h+l)) S (shrink β τ η v) d (2*η) := by
  obtain ⟨j,hj,q,law,m⟩ := average_add T h S hv d p.step_pos p.step_unit p.enough hg
  have low := inner_le hv (steps β τ η)
  have old := (span_hi hv hj.le).trans (by linarith : v/4 ≤ v)
  have le : cost d j ≤ budget β τ η d :=
    (Nat.le_add_right _ 2).trans (allowance _ hj)
  let C := pool S v d (steps β τ η) j (Row.motion h)
  have prior (a : ↥C) : rootNorm T (shift T a.val f - f) ≤ 4*step β τ η := by
    obtain ⟨r,mr,win,eq⟩ := atPool.mp a.property
    rw [←eq]
    exact df _ (Signed.mem_addWin.mpr ⟨opSet_mono _ le mr,fun i hi => (win i hi).trans old⟩)
  let b := avgShift T q Subtype.val g
  have good := hg.avg law Subtype.val
  have ex := clip_bound T law Subtype.val hg.finite hf.finite hg.nn hf.nn hg.norm hf.norm
    p.positive p.lower (by have := p.step_pos; positivity : 0 ≤ 4*step β τ η)
    prior (fun a => m _ a.property)
  refine ⟨b,good,ex.trans_lt p.add_cost,?_⟩
  intro s hs
  have e : rootNorm T (shift T (Row.motion h s) b-b) ≤ η :=
    (m _ (small_test hv _ j (Finset.mem_image_of_mem _ hs))).trans p.step_move
  have l0 := dg.weaken (Finset.Subset.refl S) low (Nat.le_add_right _ _) p.step_move s hs
  have comm (a : ↥C) : Commute (Row.motion l s) a.val := by
    obtain ⟨t,_,_,e⟩ := atPool.mp a.property
    rw [←e]; exact shift_commute _ _ _ _
  have e' := (avgShift_commute_drift T law Subtype.val hg.finite comm).trans l0
  rw [plus,two_mul]
  exact (shift_product_drift T good.finite _ _).trans (add_le_add e e')

#print axioms average_add
#print axioms sum_directions
end ConcreteF.JointWindow
