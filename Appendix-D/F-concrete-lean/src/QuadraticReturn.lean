import QuadraticRatios

/-!
# A small overlap for a quadratic translation and a base return

Use a single common refinement for the original shift and the shift
conjugated by the ratio r. Their sum is linear and transverse. The
negative tests needed here all lie on the prescribed board.
-/
open scoped Classical
open ExplicitCurve (E)
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.Motions ConcreteF.BranchGeometry
open ConcreteF.TriEnergy.Residual.FixedField (sites width sites_mono)
open ConcreteF.TriEnergy.Signed (atCore)
open ConcreteF.JointWindow (UnitVector Across)
open ConcreteF.SecondChart (Bdd)
open ConcreteF.Quadratic
noncomputable section
namespace ConcreteF.Windows.Second
set_option maxHeartbeats 1200000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

variable {T : Table Ground} {x y : ℕ} {a : First T x} (b : Second a y)
    (p : b.scales.Draw) (j : TripleIndex)
    {t k d : ℕ} {δ τ η : ℝ} {r : Groundˣ} {f : T.Point → ℝ}

def quadraticDir :=
  q (vertices b.scales p j.val.1) (vertices b.scales p j.val.2.1) (vertices b.scales p j.val.2.2)

def quadDepth (k : ℕ) := E (E (E (E k)))+1
def quadBoard (k : ℕ) := E (E (E k))+4

theorem width_step (big : primeP ≤ k) : width k ≤ (k:ℝ)⁻¹ :=
  (div_le_self (inv_nonneg.mpr (by positivity)) (by norm_num : (1:ℝ) ≤ 10)).trans
    (inv_anti₀ (Nat.cast_pos.mpr (primeP_prime.pos.trans_le big))
      (le_self_pow₀ (by exact_mod_cast primeP_prime.pos.trans_le big) (by decide)))

theorem quad_turn (big : primeP ≤ d) (room : d+5 ≤ k)
    (sr : RatFunc.C r.val ∈ opSet omegaK (d+3))
    (dr : Across T f (Row.motion (b.quadraticDir p j)) (sites k) (k:ℝ)⁻¹ (quadDepth k) η) :
    Across T (shift T (b.baseAction p j r) f)
      (Row.motion (back (vertices b.scales p j.val.2.1) (vertices b.scales p j.val.2.2)
        r (b.quadraticDir p j)))
      (sites (E k)) (width (E k)) (E (E (E (E k)))) η := by
  have cap : d+5 ≤ E (E (E (E k))) := room.trans ((E.grows _).trans
    ((E.grows _).trans ((E.grows _).trans (E.grows _))))
  have bk : primeP ≤ k := big.trans ((Nat.le_add_right _ _).trans room)
  have narrow := (width_step (bk.trans (E.grows k))).trans
    (TriEnergy.Pencil.shrink_paid big room (primeP_prime.pos.trans_le bk) le_rfl le_rfl)
  have h := dr.weaken (sites_mono (E.grows k)) le_rfl le_rfl le_rfl
  have sn : RatFunc.C (-r.val) ∈ opSet omegaK (d+4) := by rw [map_neg]; exact opSet_neg sr
  intro s hs
  have test := TriEnergy.Pencil.shift_parameter big cap (ε:=(k:ℝ)⁻¹) sn
    (show s ∈ Signed.addWin (sites (E k)) (TriEnergy.Pencil.shrink d (k:ℝ)⁻¹)
      (E (E (E (E k)))) from by
      obtain ⟨m,w⟩ := Signed.mem_addWin.mp hs
      exact Signed.mem_addWin.mpr ⟨m,fun v hv => (w v hv).trans narrow⟩)
  rw [show b.baseAction p j r = Quadratic.base (vertices b.scales p j.val.2.1)
    (vertices b.scales p j.val.2.2) r from rfl, ← conjugate, ← shift_mul,
    inv_mul_cancel_right,shift_mul,rootNorm_shift_sub]
  exact h _ test

theorem quad_pair (big : primeP ≤ t) (low : t ≤ k) (seed : b.seedDepth ≤ k)
    (later : quadBoard k ≤ b.boardDepth) (bd : primeP ≤ d) (room : d+5 ≤ k)
    (sr : RatFunc.C r.val ∈ opSet omegaK (d+3)) (sign : r.val^2 ≠ 1)
    (dp : (t:ℝ)⁻¹ ≤ δ) (d1 : δ ≤ 1) (tp : (t:ℝ)⁻¹ ≤ τ) (t1 : τ ≤ 1)
    (unit : UnitVector T f) (dr : Across T f (Row.motion (b.quadraticDir p j))
      (sites k) (k:ℝ)⁻¹ (quadDepth k) (E t:ℝ)⁻¹) :
    mass T.wt (fun i => b.fromSide p j i ∧ τ ≤ atCore T f i ∧
      τ ≤ atCore T (shift T (b.baseAction p j r) f) i) ≤ 8*δ := by
  have bk := big.trans low
  have le : k+9 ≤ E (E (E k)) := (SecondChart.plus_nine (Regular.p100 bk)).trans
    ((Budget.ground_le_E _).trans ((E.grows _).trans (E.grows _)))
  have mem (i) : Bdd omegaK k (vertices b.scales p i) := (b.scales.global_short p i).mono seed
  have a := b.scales.good p j
  have cost := Quadratic.short a (mem j.val.1) (mem j.val.2.1) (mem j.val.2.2)
    (opSet_mono _ (by omega : d+3 ≤ k) sr)
  have step := b.quad_turn p j bd room sr dr
  have wid := (width_step (bk.trans (E.grows _))).trans (WordEst.inv_mono (Regular.p100 bk) (E.grows _))
  exact b.transverse p j big (E.mono low) (by omega) later dp d1 tp t1
    (opSet_mono _ (by omega : k+7 ≤ E (E (E k))+2) cost)
    (Quadratic.linear a r) (Quadratic.off a sign) unit (ChildSide.unit_shift unit _)
    (dr.weaken (sites_mono (E.grows _)) wid (Nat.le_succ _) le_rfl) step

#print axioms quad_pair
end ConcreteF.Windows.Second
