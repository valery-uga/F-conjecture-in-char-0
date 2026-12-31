import ResidualBallPack
import ResidualProductBox

/-!
# One finite mesh for all bounded centers at a finite place

The finite net can come from compactness or from an explicit
arithmetic list. All centers meeting the size bounds use the same
map and list. The retained representatives have both upper and lower
norm bounds even at zero-weight indices.
-/
open MeasureTheory Set Filter Metric
open scoped Classical BigOperators
noncomputable section
namespace ConcreteF.TriEnergy.Residual

variable {K : Type} [NormedField K] {S : Finset K} {U b e r t : ℝ}
    {x y c a u : K} {N : ℕ}

def Covers (S : Finset K) (U e : ℝ) :=
  ∀ x : K, ‖x‖ ≤ U → ∃ y ∈ S, ‖y-x‖ ≤ e

theorem ball_cover [ProperSpace K] (U : ℝ) (he : 0 < e) :
    ∃ S : Finset K, Covers S U e := by
  obtain ⟨D,_,df,hd⟩ := (isCompact_closedBall (0:K) U).finite_cover_balls he
  refine ⟨df.toFinset,?_⟩
  intro x hx
  obtain ⟨y,hy,near⟩ := mem_iUnion₂.mp (hd (mem_closedBall_zero_iff.mpr hx))
  refine ⟨y,df.mem_toFinset.mpr hy,?_⟩
  rw [← dist_eq_norm,dist_comm]
  exact (mem_ball.mp near).le

def ballGrid (S : Finset K) (U b : ℝ) :=
  insert 1 (S.filter fun y => b < ‖y‖ ∧ ‖y‖ ≤ U)

theorem ballGrid_card (S : Finset K) (U b : ℝ) : (ballGrid S U b).card ≤ S.card + 1 :=
  (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_filter_le _ _) _)

theorem ballGrid_size (z : ↥(ballGrid S U b)) :
    z.val = 1 ∨ b < ‖z.val‖ ∧ ‖z.val‖ ≤ U :=
  by
    rcases Finset.mem_insert.mp z.property with h|h
    · exact .inl h
    exact .inr (Finset.mem_filter.mp h).2

theorem ballGrid_nonzero (hb : 0 < b) (z : ↥(ballGrid S U b)) : z.val ≠ 0 := by
  rcases ballGrid_size z with h | h
  · exact h ▸ one_ne_zero
  exact norm_pos_iff.mp (hb.trans h.1)

theorem ballGrid_bounds (hb : 0 < b) (z : ↥(ballGrid S U b)) :
    ‖z.val‖ ≤ max 1 U ∧ ‖z.val⁻¹‖ ≤ max 1 b⁻¹ := by
  rcases ballGrid_size z with h | h
  · simp [h]
  rw [norm_inv]
  have inv : ‖z.val‖⁻¹ ≤ b⁻¹ := by simpa only [one_div] using one_div_le_one_div_of_le hb h.1.le
  exact ⟨h.2.trans (le_max_right _ _),inv.trans (le_max_right _ _)⟩

def ballPick (S : Finset K) (U b : ℝ) (B : Set K) : ↥(ballGrid S U b) :=
  if h : ∃ z : ↥(ballGrid S U b), z.val ∈ B then h.choose
  else ⟨1,Finset.mem_insert_self _ _⟩

def projectBall (S : Finset K) (U b e : ℝ) (x : K) : ↥(ballGrid S U b) :=
  ballPick S U b (closedBall x (e*b))

variable [IsUltrametricDist K]

theorem projectBall_fibers [MeasurableSpace K] [BorelSpace K]
    (S : Finset K) (U : ℝ) (hb : 0 < b) (he : 0 < e) :
    Fibers (projectBall S U b e) := by
  intro y
  apply IsOpen.measurableSet
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  refine mem_of_superset (closedBall_mem_nhds x (mul_pos he hb)) fun z hz => ?_
  change projectBall S U b e z = y
  rw [projectBall,← IsUltrametricDist.closedBall_eq_of_mem hz]
  exact hx

theorem norm_close (x y : K) (nz : x ≠ 0) (near : ‖y-x‖ < ‖x‖) :
    ‖y‖ = ‖x‖ := by
  have hx := norm_pos_iff.mpr nz
  have h : ‖y/x-1‖ < 1 := by
    rw [div_sub_one nz,norm_div,div_lt_iff₀ hx,one_mul]
    exact near
  have m := unit_close h
  rwa [norm_div,div_eq_iff hx.ne',one_mul] at m

theorem projectBall_near (cover : Covers S U (e*b)) (hb : 0 < b)
    (he : 0 < e) (he' : e < 1) (small : ‖x‖ ≤ U) (good : b < ‖x‖) :
    ‖(projectBall S U b e x).val - x‖ ≤ e*‖x‖ := by
  obtain ⟨y,hy,dist⟩ := cover x small
  have same : ‖y‖ = ‖x‖ :=
    norm_close x y (norm_pos_iff.mp (hb.trans good))
      (dist.trans_lt ((mul_lt_of_lt_one_left hb he').trans good))
  have valid : y ∈ ballGrid S U b :=
    Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hy,by rw [same]; exact ⟨good,small⟩⟩)
  have exists' : ∃ z : ↥(ballGrid S U b), z.val ∈ closedBall x (e*b) :=
    ⟨⟨y,valid⟩,by rwa [mem_closedBall,dist_eq_norm]⟩
  rw [projectBall,ballPick,dif_pos exists']
  have mem := exists'.choose_spec
  rw [mem_closedBall,dist_eq_norm] at mem
  exact mem.trans (mul_le_mul_of_nonneg_left good.le he.le)

variable [ProperSpace K] [MeasurableSpace K] [BorelSpace K]

theorem ballLaw_refinement (hr : 0 < r) (he : 0 < e) (he' : e < 1)
    (hc : e*‖c‖ ≤ r) (size : ‖c‖+r ≤ U)
    (hu : u ≠ 0) (small : ‖u‖ ≤ r) (ha : a ≠ 0) (cont : ‖a‖ < 1)
    (cnt : 1 ≤ (N:ℝ)*t) (cover : Covers S U (e*(‖u‖*‖a‖^N))) :
    LocalRefinement (ballLaw c r hr) (ballLaw 1 e he)
      (fun p => p.1*p.2) (projectBall S U (‖u‖*‖a‖^N) e)
      Subtype.val t 0 0 := by
  let b := ‖u‖*‖a‖^N
  have hb : 0 < b := mul_pos (norm_pos_iff.mpr hu) (pow_pos (norm_pos_iff.mpr ha) _)
  refine ⟨by fun_prop,projectBall_fibers S U hb he,le_rfl,?_,?_⟩
  · filter_upwards [ballLaw_supported (1:K) he] with y hy
    rw [mem_closedBall,dist_eq_norm] at hy
    have same := ballLaw_small_motion hr (hy.trans_lt he')
      ((mul_le_mul_of_nonneg_right hy (norm_nonneg c)).trans hc)
      (show ‖(0:K)‖ ≤ r by simpa using hr.le)
    simp only [add_zero,mul_comm y] at same
    rw [same]
    exact TV.refl _
  refine ⟨(closedBall (0:K) b)ᶜ,measurableSet_closedBall.compl,?_,?_⟩
  · rw [compl_compl]
    exact ballLaw_small c hr hu small ha cont cnt
  filter_upwards [ballLaw_supported c hr] with x hx
  intro valid
  have good : b < ‖x‖ := not_le.mp fun le => valid (mem_closedBall_zero_iff.mpr le)
  have sx : ‖x‖ ≤ U := by
    rw [mem_closedBall,dist_eq_norm] at hx
    have le := norm_add_le (x-c) c
    rw [sub_add_cancel] at le
    linarith only [le,hx,size]
  have near := projectBall_near cover hb he he' sx good
  rw [ballLaw_round he he' (norm_pos_iff.mp (hb.trans good)) near]
  exact TV.refl _

#print axioms ballLaw_refinement
#print axioms ballGrid_bounds
#print axioms ballGrid_card
end ConcreteF.TriEnergy.Residual
