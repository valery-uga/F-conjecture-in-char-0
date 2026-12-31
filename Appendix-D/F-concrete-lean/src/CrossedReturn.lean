import CrossedLine

/-!
# Excluding a second base action on the high parent rows

Only sample ratios of depth at most E(E(copyDepth))+3 are needed.
All scale tests for this second action are unrestricted.
-/
open scoped Classical
open ExplicitCurve (E P)
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.BranchGeometry ConcreteF.Child
open ConcreteF.TriEnergy.Signed (atCore)
open ConcreteF.JointWindow (UnitVector)
noncomputable section
namespace ConcreteF.Windows.Second.LineTest
set_option maxHeartbeats 1250000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

variable {T : Table Ground} {x y : ℕ} {a : First T x} {b : Second a y}
    {p : b.scales.Draw} {j : TripleIndex} (w : b.LineTest p j)

theorem invariant_exclusion {m : Ground} (c : Ground)
    (hm : RatFunc.C m ∈ opSet omegaK b.lineScale)
    (skew : Crossed.skew m (vertices b.scales p j.val.2.1)
      (vertices b.scales p j.val.2.2) ≠ 0)
    {f : T.Point → ℝ} (hf : UnitVector T f)
    (df : ∀ r : Groundˣ, RatFunc.C r.val ∈ opSet omegaK (jump 100 b.copyDepth) →
      rootNorm T (shift T (rowOp m c r) f - f) ≤ (jump 100 b.copyDepth:ℝ)⁻¹) :
    mass T.wt (fun i => b.fromSide p j i ∧ baseThreshold ≤ atCore T f i ∧ w.High i) ≤
      2*loss := by
  have h := b.highCopy
  have high := h.trans (E.grows _)
  have prices := side_prices h
  obtain ⟨r,ok,diff⟩ := Quadratic.samples high (prices.1.trans (P.grows _))
  have lim := side_test_limit h
  have jl : jump 100 b.copyDepth ≤ b.lineScale :=
    (jump_order (by decide : 100 ≤ 102) _).trans ((Nat.le_add_right _ _).trans b.side_above)
  have err : (jump 100 b.copyDepth:ℝ)⁻¹ ≤ rate loss baseThreshold :=
    (WordEst.inv_mono (Regular.p100 high) (E_le_jump 100 _)).trans prices.2.2
  have moves (i) : rootNorm T (shift T (rowOp m c (r i)) f-f) ≤ rate loss baseThreshold :=
    (df _ (opSet_mono _ ((show E (E b.copyDepth)+1 ≤ E (E b.copyDepth)+3 by omega).trans lim)
      (JointWindow.atMul.mp (ok i)).1)).trans err
  have zp : 0 ≤ 4*sidePair := mul_nonneg (by norm_num) ((inv_nonneg.mpr
    (Nat.cast_nonneg _)).trans b.line_allowance)
  refine le_trans (ChildSide.first_return (f:=w.f) (τ:=Support.level b.clock)
    (reps_pos lp base_pos) (fun i => rowOp m c (r i)) hf base_pos (returns_bound lp ltop base_pos)
    moves (b.fromSide p j) zp ?_) ?_
  · intro i k ne
    obtain ⟨sq,small⟩ := diff i k ne
    have nz : r i*(r k)⁻¹ ≠ 1 := fun eq => sq (by rw [eq,Units.val_one,one_pow])
    rw [Quadratic.product]
    exact (w.crossing c hm (opSet_mono _ (lim.trans jl) small) skew nz).trans_eq (by ring)
  rw [sidePair,(pair_price lp ltop base_pos).2,two_mul]

#print axioms invariant_exclusion
end ConcreteF.Windows.Second.LineTest
