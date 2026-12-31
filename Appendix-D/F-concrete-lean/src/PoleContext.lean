import PoleBudget

open scoped Classical
open ExplicitCurve (H E P)
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.BranchGeometry
open ConcreteF.TriEnergy.Residual.FixedField (frameSize frame_big frame_le star_paid)
open ConcreteF.Windows.Invariant (drift drift_low)
noncomputable section
namespace ConcreteF.Windows.PoleWork
set_option maxHeartbeats 1200000
set_option maxRecDepth 4200
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD


open RationalSections.LabelHeight (isSection)
open ConcreteF.Motions
open ConcreteF.JointWindow (Valid)
structure Context (T : Table Ground) (x : ℕ) where
  clock : ℕ
  large : 100 ≤ clock
  big : primeP ≤ x
  le : x ≤ clock
  room : jump 550 clock ≤ actionDepth
  dir : RatFunc Ground
  nz : dir ≠ 0
  lin : isSection dir
  short : dir ∈ opSet omegaK clock

namespace Context
variable {T : Table Ground} {x : ℕ} (b : Context T x)
def rayStart := jump 301 b.clock
def rayLast := jump 550 b.clock
theorem high : primeP ≤ b.clock := b.big.trans b.le
theorem pay_end : PoleBudget.pay b.clock ≤ actionDepth :=
  (jump_order (by decide : 500 ≤ 550) _).trans b.room
def testSize := jump 400 b.clock
def fineSize := jump 450 b.clock
def starLoss := (b.testSize:ℝ)⁻¹
def fine := (b.fineSize:ℝ)⁻¹

theorem highTest : primeP ≤ b.testSize := b.high.trans ((jump 400).grows _)
theorem higherTest : b.testSize ≤ b.fineSize := jump_order (by decide) _
theorem highFine : primeP ≤ b.fineSize := b.highTest.trans b.higherTest
theorem error_pos : 0 < b.starLoss := WordEst.inv_pos_of (Regular.p100 b.highTest)
theorem fine_pos : 0 < b.fine := WordEst.inv_pos_of (Regular.p100 b.highFine)
theorem error_one : b.starLoss ≤ 1 :=
  inv_le_one_of_one_le₀ (by exact_mod_cast primeP_prime.pos.trans_le b.highTest)
theorem fine_error : b.fine ≤ b.starLoss :=
  WordEst.inv_mono (Regular.p100 b.highTest) b.higherTest

theorem star_size : E (frameSize b.testSize) ≤ jump 405 b.clock := by
  have a := (star_paid b.highTest).trans ((E_le_jump 400 _).trans (jump_twice _ _))
  exact Price.budget (Price.budget (Price.budget (Price.budget a)))

theorem star_room : E (frameSize b.testSize) ≤ b.fineSize :=
  b.star_size.trans (jump_order (by decide) _)

theorem fine_allowance : 4*b.fine ≤ (drift (frameSize b.testSize))^2 := by
  let n := jump 405 b.clock
  have hi := (frame_big b.highTest).trans ((E.grows _).trans b.star_size)
  have low : 100 ≤ n := Regular.p100 hi
  have cap : 4*n ≤ b.fineSize :=
    (Nat.mul_le_mul_right _ (by omega : 4 ≤ 10*n)).trans
    ((WordEst.extra low).trans ((P_le_jump 0 _).trans (jump_comp (by decide) (by decide))))
  have ee := b.star_size
  have e : 4*E (frameSize b.testSize) ≤ b.fineSize := (Nat.mul_le_mul_left _ ee).trans cap
  have t := (frame_big b.highTest).trans (E.grows _)
  have pn := primeP_prime.pos.trans_le t
  have p : 0 < (E (frameSize b.testSize):ℝ) := Nat.cast_pos.mpr pn
  have pf := primeP_prime.pos.trans_le b.highFine
  refine le_trans ?_ (drift_low (frame_big b.highTest)).1
  rw [fine,←div_eq_mul_inv,←one_div,div_le_div_iff₀ (Nat.cast_pos.mpr pf) p,one_mul]
  exact_mod_cast e

theorem fine_to_pay : E b.fineSize ≤ PoleBudget.pay b.clock :=
  ((E_le_jump 450 _).trans (jump_twice _ _)).trans (jump_order (by decide) _)

theorem line_tight : PoleBudget.drift b.clock ≤ drift (frameSize b.testSize) := by
  have a := WordEst.inv_mono (Regular.p100 b.highFine) ((E.grows _).trans b.fine_to_pay)
  have h := Invariant.payment (frame_big b.highTest)
  have e : PoleBudget.drift b.clock ≤ 4*b.fine := a.trans
    (by change b.fine ≤ _; linarith only [b.fine_pos])
  exact (e.trans b.fine_allowance).trans (pow_le_of_le_one h.1.pos.le h.2.1 (by decide))

def feeSize := jump 380 b.clock
def fee := (b.feeSize:ℝ)⁻¹
def bar := (E b.feeSize:ℝ)⁻¹
def target := (E b.fineSize:ℝ)⁻¹

theorem fee_big : primeP ≤ b.feeSize :=
  b.high.trans ((jump 380).grows _)
theorem fee_top : b.fee ≤ 1 :=
  inv_le_one_of_one_le₀ (by exact_mod_cast primeP_prime.pos.trans_le b.fee_big)
theorem fee_pos : 0 < b.fee := WordEst.inv_pos_of (Regular.p100 b.fee_big)
theorem bar_small : b.bar ≤ b.fee :=
  WordEst.inv_mono (Regular.p100 b.fee_big) (E.grows _)
theorem fee_next : E (E b.feeSize) ≤ b.testSize :=
  (Price.budget ((E_le_jump 380 _).trans (jump_twice 380 _))).trans (jump_order (by decide) _)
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


structure Pivot (m : Posn Ground) : Prop where
  short : small omegaK b.rayStart m
  tangent : m RatFunc.X - m 0 ∈ opSet omegaK b.rayStart
  linear : isSection (m RatFunc.X - m 0)
  scale : ∃ c : Ground, RatFunc.C c ∈ opSet omegaK b.rayStart ∧
    ∃ D : Groundˣ → Posn Ground, Signed.Scales (Row.motion b.dir) D ∧
      ∀ r, D r = Oblique.act m c r ∨ D r = (Oblique.act m c r)⁻¹

#print axioms line_tight
end Context
end ConcreteF.Windows.PoleWork
