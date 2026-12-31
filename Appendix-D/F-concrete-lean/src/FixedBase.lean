import FixedActual

/-!
# A base dilation fixing the prescribed line of the placement

The coverage threshold is fixed using t before the caller asks for η
and a continuation K. The common window can then be used for ratios.
-/
open scoped Classical
open ExplicitCurve (H E Size)
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.FixedPencil
open ConcreteF.BranchGeometry ConcreteF.SecondChart
open ConcreteF.JointWindow (Near UnitVector)
open ConcreteF.TriEnergy.Residual.FixedField (sites)
noncomputable section
namespace ConcreteF.Windows.Second
set_option maxHeartbeats 1050000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

variable {T : Table Ground} {x y : ℕ} {a : First T x} (b : Second a y)
variable (p : b.scales.Draw) (j : TripleIndex)

def baseLine : Pt Ground :=
  axis (vertices b.scales p j.val.2.1) (vertices b.scales p j.val.2.2)

def baseAction := rowOp (b.baseLine p j).2 (b.baseLine p j).1

theorem copy_small (i) : Bdd omegaK b.copyDepth (vertices b.scales p i) :=
  (b.scales.global_short p i).mono ((jump 28).grows b.seedDepth)

theorem base_short : Bdd omegaK (b.copyDepth+4) (b.baseLine p j) :=
  axis_small (b.copy_small p _) (b.copy_small p _)

theorem has_pencil {i : T.Active} (side : b.fromSide p j i) (extra : b.enriched p j i) :
    existsAt T (b.baseLine p j) b.copyDepth i := by
  obtain ⟨_,e⟩ := extra
  exact configuration (b.scales.good p j) (b.copy_small p _) (b.copy_small p _)
    (b.copy_small p _) side.1 e

structure BaseWindow (K : Size) (t A n : ℕ) (α η : ℝ) where
  r : ℕ
  low : E A ≤ r
  price : K r ≤ n
  f : T.Point → ℝ
  unit : UnitVector T f
  motion : Near T f (b.baseAction p j) (sites r) (r:ℝ)⁻¹ (K r) η
  cover : mass T.wt (fun i => b.fromSide p j i ∧ b.enriched p j i ∧
    f (row T T.core i) < (E t:ℝ)⁻¹/2) ≤ α

variable {t A n : ℕ} {α η : ℝ}

theorem base_window (core : Core T) (K : Size) (early : b.copyDepth ≤ t) (le : t ≤ A)
    (la : (t:ℝ)⁻¹ ≤ α) (ha : α ≤ 1) (he : (A:ℝ)⁻¹ ≤ η) (he1 : η ≤ 1)
    (cost : H 6 K (E A) ≤ n) (room : n ≤ actionDepth) :
    Nonempty (b.BaseWindow p j K t A n α η) := by
  obtain ⟨r,lower,paid,f,v,dr,miss⟩ := FixedPencil.actual K core b.highCopy early le
    (b.base_short p j) la ha he he1 (cost.trans room)
  refine ⟨⟨r,lower,paid.trans cost,f,v,dr,?_⟩⟩
  exact (mass_mono T.wt_nn (fun _ e => ⟨b.has_pencil p j e.1 e.2.1,e.2.2⟩)).trans miss

theorem base_at (core : Core T) (k : ℕ) (early : b.copyDepth ≤ t) (le : t ≤ A)
    (la : (t:ℝ)⁻¹ ≤ α) (ha : α ≤ 1) (he : (A:ℝ)⁻¹ ≤ η) (he1 : η ≤ 1)
    (cost : jump (k+8) A ≤ n) (room : n ≤ actionDepth) :
    Nonempty (b.BaseWindow p j (jump k) t A n α η) :=
  b.base_window p j core _ early le la ha he he1
    ((Regular.later k _).trans ((((jump _).mono (E_le_jump 0 A)).trans
      (jump_comp (Nat.lt_succ_self _) (by omega))).trans cost)) room

#print axioms base_at
end ConcreteF.Windows.Second
