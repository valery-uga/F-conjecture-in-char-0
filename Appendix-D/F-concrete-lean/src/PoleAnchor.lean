import PoleContext
open scoped Classical
open ExplicitCurve (H E P)
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.Physical ConcreteF.Motions
open ConcreteF.TriEnergy.Residual.FixedField (sites sites_mono frameSize)
open ConcreteF.TriEnergy.Signed (moveConst atCore window)
open ConcreteF.JointWindow (UnitVector Across)
open ConcreteF.Windows.Invariant (probeDepth oneScalar)
noncomputable section
namespace ConcreteF.Windows.PoleWork.Context
set_option maxHeartbeats 1400000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {T : Table Ground} {x : ℕ} (b : Context T x)

def rayFlat := jump 125 b.rayStart
def rayUnit := jump 303 b.clock
def rayError := LinearChild.loss b.rayUnit

theorem ray_le : x ≤ b.rayStart := b.le.trans ((jump 301).grows _)
theorem ray_high : primeP ≤ b.rayStart := b.big.trans b.ray_le
theorem ray_big : primeP ≤ b.rayFlat := b.ray_high.trans ((jump 125).grows _)
theorem ray_cap : b.rayFlat ≤ jump 302 b.clock :=
  jump_comp (by decide : 125 < 302) (by decide : 301 < 302)
theorem ray_unit : b.rayFlat ≤ b.rayUnit := b.ray_cap.trans (jump_order (by decide) _)
theorem ray_end : b.rayLast ≤ actionDepth := b.room
structure RayAnchor where
  r : ℕ
  low : PoleBudget.pay b.clock ≤ r
  upper : jump 502 r ≤ b.rayLast
  f : T.Point → ℝ
  unit : UnitVector T f
  motion : Across T f (Row.motion b.dir) (sites r) (r:ℝ)⁻¹ (jump 502 r) (PoleBudget.drift b.clock)
  cover : mass T.wt (fun i => Cert (plane x) (T.colors i) ∧
    atCore T f i < b.starLoss) ≤ b.rayError

theorem anchor_exists (core : Core T) : Nonempty b.RayAnchor := by
  have hi := b.ray_big.trans b.ray_unit
  have lo : b.rayUnit ≤ PoleBudget.pay b.clock := jump_order (by decide) _
  have high : b.clock ≤ b.rayUnit := (jump 303).grows _
  have cap : rise (jump 502) (0+120) (PoleBudget.pay b.clock) ≤ b.rayLast := by
    rw [rise_eq]
    exact (Support.higher (by decide : 120 ≤ 502) _).trans
      (jump_comp (by decide) (by decide))
  obtain ⟨r,ar,kr,f,hf,dr,cov⟩ := LinearChild.translation_tail (jump 502) core 0 b.big
    (b.le.trans high) lo le_rfl le_rfl (LinearChild.top (hi.trans lo)) b.lin
    (opSet_mono _ high b.short) (cap.trans b.room)
  have dep : jump 502 r ≤ rise (jump 502) 0 r := by
    rw [rise_eq]; exact ExplicitCurve.pays_call _ _ _
  have level : b.starLoss ≤ LinearChild.loss (jump 110 b.rayUnit) :=
    WordEst.inv_mono (Regular.p100 (hi.trans ((jump 110).grows _)))
      (jump_comp (by decide) (by decide))
  exact ⟨⟨r,ar,dep.trans (kr.trans cap),f,hf,
    dr.weaken (Finset.Subset.refl _) le_rfl dep le_rfl,
    (mass_mono T.wt_nn (fun _ i => ⟨i.1,i.2.trans_le level⟩)).trans cov⟩⟩

#print axioms anchor_exists
end ConcreteF.Windows.PoleWork.Context
