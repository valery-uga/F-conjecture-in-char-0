import ObliqueOverlap
import ObliqueFreqFour
import ObliqueMixedBounded
import ObliqueQuartetChart

/-!
# Accuracy independent of the scalar samples for the last side

The parent witness controls the original line on every later test.
Its motion estimate is small enough for two uses of the star test,
including the one after the new pole has been chosen.
-/
open scoped Classical
open ExplicitCurve (H E P)
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.BranchGeometry
open ConcreteF.TriEnergy.Residual.FixedField (frameSize frame_big frame_le star_paid)
open ConcreteF.Windows.Invariant (drift drift_low)
noncomputable section
namespace ConcreteF.Windows.Second
set_option maxHeartbeats 1200000
set_option maxRecDepth 4200
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

variable {T : Table Ground} {x y : ℕ} {a : First T x} (b : Second a y)

def testSize := jump 20000 b.clock
def fineSize := jump 30000 b.clock
def starLoss := (b.testSize:ℝ)⁻¹
def fine := (b.fineSize:ℝ)⁻¹

theorem line_testSize : b.lineScale ≤ b.testSize := jump_order (by decide) _
theorem highTest : primeP ≤ b.testSize := b.line_high.trans b.line_testSize
theorem higherTest : b.testSize ≤ b.fineSize := jump_order (by decide) _
theorem highFine : primeP ≤ b.fineSize := b.highTest.trans b.higherTest
theorem error_pos : 0 < b.starLoss := WordEst.inv_pos_of (Regular.p100 b.highTest)
theorem fine_pos : 0 < b.fine := WordEst.inv_pos_of (Regular.p100 b.highFine)
theorem error_one : b.starLoss ≤ 1 :=
  inv_le_one_of_one_le₀ (by exact_mod_cast primeP_prime.pos.trans_le b.highTest)
theorem fine_error : b.fine ≤ b.starLoss :=
  WordEst.inv_mono (Regular.p100 b.highTest) b.higherTest

theorem star_size : E (frameSize b.testSize) ≤ jump 20005 b.clock := by
  have a := (star_paid b.highTest).trans ((E_le_jump 20000 _).trans (jump_twice _ _))
  exact Price.budget (Price.budget (Price.budget (Price.budget a)))

theorem star_room : E (frameSize b.testSize) ≤ b.fineSize :=
  b.star_size.trans (jump_order (by decide) _)

theorem fine_allowance : 4*b.fine ≤ (drift (frameSize b.testSize))^2 := by
  let n := jump 20005 b.clock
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

theorem fine_to_pay : E b.fineSize ≤ Support.pay b.clock :=
  ((E_le_jump 30000 _).trans (jump_twice _ _)).trans (jump_order (by decide) _)

theorem line_tight : Support.drift b.clock ≤ drift (frameSize b.testSize) := by
  have a := WordEst.inv_mono (Regular.p100 b.highFine) ((E.grows _).trans b.fine_to_pay)
  have h := Invariant.payment (frame_big b.highTest)
  have e : Support.drift b.clock ≤ 4*b.fine := a.trans
    (by change b.fine ≤ _; linarith only [b.fine_pos])
  exact (e.trans b.fine_allowance).trans (pow_le_of_le_one h.1.pos.le h.2.1 (by decide))

theorem error_level : b.starLoss ≤ Support.level b.clock :=
  WordEst.inv_mono (Regular.p100 b.line_high) b.line_testSize

theorem test_room : b.testSize ≤ actionDepth :=
  b.higherTest.trans (((E.grows _).trans b.fine_to_pay).trans (b.pay_room.trans b.lateReady.room))

theorem copy_test : b.copyDepth+4 ≤ b.testSize :=
  ((Nat.add_le_add ((jump 102).grows _) (by decide : 4 ≤ 9)).trans b.side_above).trans b.line_testSize

#print axioms line_tight
#print axioms fine_allowance
end ConcreteF.Windows.Second
