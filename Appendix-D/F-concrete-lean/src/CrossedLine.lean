import CrossedRate

/-!
# A transverse pair from the high line witness

The two directions are the reversed parent line and its forward
image under a row action with a different slope.
-/
open scoped Classical
open ExplicitCurve (E P)
open RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.BranchGeometry
open ConcreteF.TriEnergy.Signed (atCore)
open ConcreteF.TriEnergy.Residual.FixedField (sites width)
open ConcreteF.JointWindow (UnitVector Across)
open ConcreteF.SecondChart (Bdd sec)
open ConcreteF.Child (loss baseThreshold)
noncomputable section
namespace ConcreteF.Windows.Second
set_option maxHeartbeats 1200000
set_option maxRecDepth 4600
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

variable {T : Table Ground} {x y : ℕ} {a : First T x} {b : Second a y}
    {p : b.scales.Draw} {j : TripleIndex} (w : b.LineTest p j)

namespace LineTest

theorem above : E b.lineScale ≤ w.r := b.line_to_pay.trans w.low
theorem large : primeP ≤ w.r := b.line_high.trans ((E.grows _).trans w.above)

theorem paying : E (E w.r)+4 ≤ b.boardDepth := by
  have h : E (E w.r) ≤ jump 1 w.r := Price.budget (E_le_jump 0 _)
  exact (Nat.add_le_add h (by decide : 4 ≤ 9)).trans
    ((RayStage.prep (Regular.p100 w.large) (by decide : 1 < 50000)).trans
      (w.price.trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))))

theorem translate {u v : RatFunc Ground}
    (su : u ∈ opSet omegaK b.lineDepth) (sv : v ∈ opSet omegaK b.lineDepth)
    (lu : runs (b.location p j) (b.side p j) u) (lv : runs (b.location p j) (b.side p j) v) :
    Across T w.f (Row.motion (v-u)) (sites w.r) (width w.r) (E (E (E w.r)))
      (E b.lineScale:ℝ)⁻¹ :=
  ((w.motion u su lu).2 v sv lv).weaken (Finset.Subset.refl _) (width_step w.large)
    ((Child.threeE _).trans (jump_order (by decide) _))
    (WordEst.inv_mono ((Regular.p100 b.line_high).trans (E.grows _)) b.line_to_pay)

theorem forward :
    Across T w.f (Row.motion (b.side p j)) (sites w.r) (width w.r)
      (E (E (E w.r))) (E b.lineScale:ℝ)⁻¹ := by
  have s (i) := opSet_mono _ b.atLine (b.copy_small p i).sec_mem
  exact w.translate (s j.val.2.1) (s j.val.2.2) (base_runs _ _) (last_runs _ _)

theorem reverse :
    Across T w.f (Row.motion (label b.scales p j.val.2.1 - label b.scales p j.val.2.2))
      (sites w.r) (width w.r) (E (E (E w.r))) (E b.lineScale:ℝ)⁻¹ := by
  have s (i) := opSet_mono _ b.atLine (b.copy_small p i).sec_mem
  exact w.translate (s j.val.2.2) (s j.val.2.1) (last_runs _ _) (base_runs _ _)

theorem turn (m c : Ground) (r : Groundˣ) :
    Across T (shift T (rowOp m c r) w.f)
      (Row.motion (Crossed.image m c r (vertices b.scales p j.val.2.1)
        (vertices b.scales p j.val.2.2))) (sites w.r) (width w.r)
        (E (E (E w.r))) (E b.lineScale:ℝ)⁻¹ := by
  intro s hs
  rw [← Crossed.turn,← shift_mul,inv_mul_cancel_right,shift_mul,rootNorm_shift_sub]
  exact w.forward s hs

def High (i : T.Active) := Support.level b.clock ≤ atCore T w.f i

theorem crossing {m : Ground} {r : Groundˣ} (c : Ground)
    (hm : RatFunc.C m ∈ opSet omegaK b.lineScale)
    (hr : RatFunc.C r.val ∈ opSet omegaK b.lineScale)
    (skew : Crossed.skew m (vertices b.scales p j.val.2.1)
      (vertices b.scales p j.val.2.2) ≠ 0) (ne : r ≠ 1) :
    mass T.wt (fun i => b.fromSide p j i ∧ w.High i ∧ Support.level b.clock ≤
      atCore T (shift T (rowOp m c r) w.f) i) ≤ 8*sidePair := by
  have s := b.line_high
  have room : b.lineScale+9 ≤ E (E w.r) :=
    (SecondChart.plus_nine (Regular.p100 s)).trans ((Budget.ground_le_E _).trans
      (w.above.trans ((E.grows _).trans (E.grows _))))
  have lower : b.copyDepth ≤ b.lineScale :=
    (E.grows _).trans b.copy_to_line
  have sz (i) := (b.copy_small p i).mono lower
  have cost := Crossed.short (sz j.val.2.1) (sz j.val.2.2) hm hr c
  have seed := ((jump 28).grows b.seedDepth).trans lower
  have top := (pair_price Child.lp Child.ltop base_pos).1
  have unit : (b.lineScale:ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast primeP_prime.pos.trans_le s)
  exact b.transverse p j s w.above (by omega) w.paying b.line_allowance top
    le_rfl unit (opSet_mono _ (by omega : b.lineScale+4 ≤ E (E w.r)+2) cost)
    (Crossed.simple _ _ _ _ _) (Crossed.off (b.scales.good p j) skew ne c)
    w.unit (ChildSide.unit_shift w.unit _) w.reverse (w.turn m c r)

#print axioms crossing
end LineTest
end ConcreteF.Windows.Second
