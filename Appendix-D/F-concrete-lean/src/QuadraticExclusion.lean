import QuadraticCost

/-!
# Exclusion of the quadratic side in the wrong-color argument

The side Q joins the first vertex to the quadratic mark. Any function
with the stated translation estimates is small on almost all enriched
confined rows. No separate assumption on base motion remains.
-/
open scoped Classical
open ExplicitCurve (E P)
open ConcreteF.Child ConcreteF.TriEnergy ConcreteF.Final
open ConcreteF.JointWindow (UnitVector Across Near)
open ConcreteF.TriEnergy.Residual.FixedField (sites width)
open ConcreteF.TriEnergy.Signed (atCore)
noncomputable section
namespace ConcreteF.Windows.Second
set_option maxHeartbeats 1400000
set_option maxRecDepth 4600
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

variable {T : Table Ground} {x y : ℕ} {a : First T x} (b : Second a y)
    (p : b.scales.Draw) (j : TripleIndex)
    {v t k : ℕ} {δ τ : ℝ} {f : T.Point → ℝ}

theorem exclude_quadratic (core : Core T) (early : b.copyDepth ≤ v)
    (dp : (v:ℝ)⁻¹ ≤ δ) (d1 : δ ≤ 1) (hi : E (E v) ≤ t)
    (tp : (t:ℝ)⁻¹ ≤ τ) (t1 : τ ≤ 1)
    (next : jump 12 t ≤ k) (later : jump 5 k ≤ b.boardDepth)
    (unit : UnitVector T f) (dr : Across T f (Row.motion (b.quadraticDir p j))
      (sites k) (k:ℝ)⁻¹ (jump 5 k) (E t:ℝ)⁻¹) :
    mass T.wt (fun i => b.fromSide p j i ∧ b.enriched p j i ∧ τ ≤ atCore T f i) ≤ 3*δ := by
  have bv := b.highCopy.trans early
  have vt := (E.grows v).trans ((E.grows _).trans hi)
  have big := bv.trans vt
  have tk := ((jump 12).grows _).trans next
  have bk := big.trans tk
  have small : jump 9 t ≤ actionDepth :=
    (jump_order (by decide : 9 ≤ 12) t).trans (next.trans
      (((jump 5).grows _).trans (later.trans b.lateReady.room)))
  obtain ⟨np,dd,few,per,prec,r1⟩ := quad_rates bv dp d1 hi
  obtain ⟨w⟩ := b.base_at p j core 1 early vt dp d1 prec r1 (le_refl (jump 9 t)) small
  have td := (E.grows t).trans w.low
  have bd := big.trans td
  have mov : Near T w.f (b.baseAction p j) (sites w.r) (width w.r)
      (E w.r+1) (rate δ (quadLevel v)) := by
    have plus : E w.r + 9 ≤ P (E w.r) := SecondChart.plus_nine (Regular.p100 (bd.trans (E.grows _)))
    have limit : E (E w.r) ≤ jump 1 w.r := Price.budget (E_le_jump 0 w.r)
    exact w.motion.weaken (Finset.Subset.refl _) (width_step bd)
      ((show E w.r+1 ≤ P (E w.r) by omega).trans ((Budget.ground_le_E _).trans limit)) le_rfl
  have seed := ((jump 28).grows b.seedDepth).trans (early.trans (vt.trans tk))
  have overlap : quadBoard k ≤ b.boardDepth :=
    (quad_board bk).trans ((jump_order (by decide) _).trans later)
  exact b.quad_total p j big tk seed overlap bd ((quad_start big w.price).trans next)
    dd d1 np (few.trans (td.trans (P.grows _))) per tp t1 w.unit mov w.cover unit
    (dr.weaken (Finset.Subset.refl _) le_rfl (quad_depth bk) le_rfl)

#print axioms exclude_quadratic
end ConcreteF.Windows.Second
