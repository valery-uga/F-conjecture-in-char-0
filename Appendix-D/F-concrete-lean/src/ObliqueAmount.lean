import ObliquePole

/-!
# The two budgets for the new pole

The test level precedes the requested drift. The expression depth for
the pole chart follows selection of the affine sample. The multiplier
contracting the parent line is chosen after the new base window.
-/
open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.JointWindow (Valid)
open ExplicitCurve (E P)
noncomputable section
namespace ConcreteF.Windows.Second
set_option maxHeartbeats 1250000
set_option maxRecDepth 4550
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

variable {T : Table Ground} {x y : ℕ} {a : First T x} (b : Second a y)
    {p : b.scales.Draw} {j : TripleIndex}

def feeSize := jump 16000 b.clock
def fee := (b.feeSize:ℝ)⁻¹
def bar := (E b.feeSize:ℝ)⁻¹
def target := (E b.fineSize:ℝ)⁻¹

theorem fee_big : primeP ≤ b.feeSize :=
  b.flat_large.trans (b.flat_cap.trans (jump_order (by decide) _))
theorem fee_top : b.fee ≤ 1 :=
  inv_le_one_of_one_le₀ (by exact_mod_cast primeP_prime.pos.trans_le b.fee_big)
theorem fee_pos : 0 < b.fee := WordEst.inv_pos_of (Regular.p100 b.fee_big)
theorem bar_small : b.bar ≤ b.fee :=
  WordEst.inv_mono (Regular.p100 b.fee_big) (E.grows _)
theorem fee_next : E (E b.feeSize) ≤ b.testSize :=
  (Price.budget ((E_le_jump 16000 _).trans (jump_twice 16000 _))).trans (jump_order (by decide) _)
theorem fee_lower : b.starLoss ≤ b.bar :=
  WordEst.inv_mono (Regular.p100 (b.fee_big.trans (E.grows _)))
    ((E.grows _).trans b.fee_next)
theorem fee_star : b.starLoss ≤ b.fee := b.fee_lower.trans b.bar_small
theorem fine_bar : b.fine ≤ b.bar := b.fine_error.trans b.fee_lower

theorem room_for_mix : Valid b.fee b.bar b.fine :=
  ⟨b.fee_pos,b.fee_top,b.fine_pos.trans_le b.fine_bar,b.bar_small.trans b.fee_top,
    b.fine_pos,b.fine_error.trans b.error_one⟩

theorem after_mix : b.starLoss ≤ JointWindow.level b.fee b.bar :=
  (WordEst.inv_mono (Regular.p100 (b.fee_big.trans ((E.grows _).trans (E.grows _))))
    b.fee_next).trans (ObliqueMixed.level_paid (b.fee_big.trans (E.grows _))
      b.room_for_mix b.bar_small le_rfl)

theorem bar_half : b.bar ≤ 1/2 :=
  (Child.loss_low (b.fee_big.trans (E.grows _))).trans (by norm_num [Child.loss])

theorem end_price : b.lastDepth ≤ actionDepth :=
  (jump_order (by decide : 69000 ≤ 70000) _).trans (((Nat.le_add_left _ _).trans
    (Nat.le_add_right _ _)).trans b.lateReady.room)

variable {b}
namespace LineTest
variable (w : b.LineTest p j)

def laterInput := jump 40 w.r
theorem sample_big : primeP ≤ w.sampleSize := w.large.trans ((jump 20).grows _)
theorem sample_next : jump 10 w.sampleSize ≤ w.laterInput :=
  jump_comp (by decide : 10 < 40) (by decide : 20 < 40)
theorem above_later : E b.fineSize ≤ w.laterInput := w.short.trans ((jump 40).grows _)
theorem above_fee : b.feeSize ≤ w.laterInput :=
  (jump_order (by decide : 16000 ≤ 30000) _).trans ((E.grows _).trans w.above_later)
theorem target_input : (w.laterInput:ℝ)⁻¹ ≤ b.target :=
  WordEst.inv_mono (Regular.p100 (b.highFine.trans (E.grows _))) w.above_later
theorem later_bound (h : w.Tight) : jump 100 w.laterInput ≤ b.lastDepth :=
  (jump_comp (by decide : 100 < 40000) (by decide : 40 < 40000)).trans (w.cost h)
theorem affine_bound (h : w.Tight) : jump 10 w.sampleSize ≤ b.lastDepth :=
  w.sample_next.trans (((jump 100).grows _).trans (w.later_bound h))

theorem after_new {q : ℕ} (h : w.Tight) (up : q ≤ jump 32 w.laterInput) :
    E (jump 20 q) ≤ b.lastDepth ∧ q ≤ jump 30000 w.r := by
  have e : jump 20 q ≤ jump 35 w.laterInput :=
    ((jump 20).mono up).trans (jump_comp (by decide) (by decide))
  exact ⟨((Price.budget e).trans (jump_order (by decide) _)).trans (w.later_bound h),
    up.trans (jump_comp (by decide) (by decide))⟩

#print axioms after_new
end LineTest
end ConcreteF.Windows.Second
