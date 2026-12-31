import CrossedAxis

/-!
# Scalar bounds for returns under a different pencil

Use the base threshold already paid for by the child construction.
The pair allowance and number of samples are independent of any
choices made after the supporting-line window.
-/
open scoped Classical
open ExplicitCurve (E P)
open ConcreteF.Child ConcreteF.CRT
open ConcreteF.Windows.Regular
noncomputable section
namespace ConcreteF.Windows.Second
set_option maxHeartbeats 950000
set_option maxRecDepth 4000
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

def sidePair := pairLoss loss baseThreshold

theorem base_pos : 0 < baseThreshold := by norm_num [baseThreshold,sampleN]

theorem side_prices {u : ℕ} (big : primeP ≤ u) :
    reps loss baseThreshold ≤ E u ∧ (E u:ℝ)⁻¹ ≤ sidePair ∧
      (E u:ℝ)⁻¹ ≤ rate loss baseThreshold := by
  have hi := p100 big
  have lo := Rate.small big (loss_low big)
  have b := Rate.small big (baseThreshold_ge big)
  have r := reps_cost big lo b
  have p := r.pow (Within.start r.base r.base)
  have a := lo.divide ((Within.start r.base (show 8 ≤ u by omega)).mul p)
    (Nat.mul_pos (by decide) (pow_pos (reps_pos lp base_pos) _))
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] at a
  have dr := (lo.multiply b).by_num 4 (by norm_num : (4:ℝ) = ((4:ℕ):ℝ)) (by decide) (by omega)
  exact ⟨r.pay (by omega),a.lower (by omega),dr.lower (by omega)⟩

theorem side_test_limit {u : ℕ} (big : primeP ≤ u) :
    E (E u)+3 ≤ jump 100 u := by
  have e : E (E u) ≤ jump 1 u := Price.budget (E_le_jump 0 _)
  exact (Nat.add_le_add e (by decide : 3 ≤ 9)).trans
    (RayStage.prep (p100 big) (by decide))

variable {T : Table Ground} {x y : ℕ} {a : First T x} (b : Second a y)

def lineScale := jump 10008 b.clock
theorem side_above : jump 102 b.copyDepth+9 ≤ b.lineScale :=
  (Nat.add_le_add_right (((jump 102).mono b.copy_price).trans
    (jump_comp (by decide : 102 < 10004) (by decide))) _).trans
    (RayStage.prep b.large (by decide))

theorem line_high : primeP ≤ b.lineScale :=
  b.highCopy.trans (((jump 102).grows _).trans ((Nat.le_add_right _ _).trans b.side_above))

theorem copy_to_line : E b.copyDepth ≤ b.lineScale :=
  (E_le_jump 102 _).trans ((Nat.le_add_right _ _).trans b.side_above)

theorem line_allowance : (b.lineScale:ℝ)⁻¹ ≤ sidePair :=
  (WordEst.inv_mono ((p100 b.highCopy).trans (E.grows _)) b.copy_to_line).trans
    (side_prices b.highCopy).2.1

theorem line_to_pay : E b.lineScale ≤ Support.pay b.clock :=
  ((E_le_jump 10008 _).trans (jump_twice 10008 _)).trans (jump_order (by decide) _)

theorem pay_room : Support.pay b.clock ≤ b.boardDepth :=
  (jump_order (by decide : 40000 ≤ 70000) _).trans
    ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))

theorem line_room : jump 102 b.copyDepth ≤ b.boardDepth :=
  (Nat.le_add_right _ _).trans (b.side_above.trans
    ((E.grows _).trans (b.line_to_pay.trans b.pay_room)))

#print axioms side_prices
#print axioms line_room
end ConcreteF.Windows.Second
