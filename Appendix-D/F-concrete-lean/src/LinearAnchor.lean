import LinearScalar

/-! The regular parent supplies one common constant translation witness. -/
open scoped Classical
open ExplicitCurve (H E P)
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.Physical ConcreteF.Motions
open ConcreteF.TriEnergy.Residual.FixedField (sites sites_mono frameSize)
open ConcreteF.TriEnergy.Signed (moveConst atCore window)
open ConcreteF.JointWindow (UnitVector Across)
open ConcreteF.Windows.Invariant (probeDepth oneScalar)
noncomputable section
namespace ConcreteF.Windows.Second
set_option maxHeartbeats 1400000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {T : Table Ground} {x y : ℕ} {a : First T x} (b : Second a y)

def rayFlat := jump 125 b.rayStart
def rayUnit := jump 11003 b.clock
def rayError := LinearChild.loss b.rayUnit

theorem ray_le : x ≤ b.rayStart := a.enters.trans ((first_ge _).trans
  ((b.range.early.trans b.enters).trans ((jump 11001).grows _)))
theorem ray_high : primeP ≤ b.rayStart := a.limits.large.trans b.ray_le
theorem ray_big : primeP ≤ b.rayFlat := b.ray_high.trans ((jump 125).grows _)
theorem ray_cap : b.rayFlat ≤ jump 11002 b.clock :=
  jump_comp (by decide : 125 < 11002) (by decide : 11001 < 11002)
theorem ray_unit : b.rayFlat ≤ b.rayUnit := b.ray_cap.trans (jump_order (by decide) _)
theorem ray_end : b.rayLast ≤ actionDepth :=
  (jump_order (by decide : 50000 ≤ 70000) b.clock).trans
    (b.below.trans (budgetAt_le (by decide : 999993 ≤ 999997)))

structure RayAnchor where
  r : ℕ
  low : Support.pay b.clock ≤ r
  upper : jump 40002 r ≤ b.rayLast
  f : T.Point → ℝ
  unit : UnitVector T f
  motion : Across T f moveConst (sites r) (r:ℝ)⁻¹ (jump 40002 r) (Support.drift b.clock)
  cover : mass T.wt (fun i => Cert (plane x) (T.colors i) ∧
    atCore T f i < b.starLoss) ≤ b.rayError

theorem anchor_exists (core : Core T) : Nonempty b.RayAnchor := by
  have hi := b.ray_big.trans b.ray_unit
  have lo : b.rayUnit ≤ Support.pay b.clock := jump_order (by decide) _
  have cap : H 8 (jump 40002) (Support.pay b.clock) ≤ b.rayLast :=
    (Support.higher (by decide : 8 ≤ 40002) _).trans (jump_comp (by decide) (by decide))
  obtain ⟨r,ar,kr,f,hf,dr,cov⟩ := LinearChild.window core hi lo
    (small.one omegaK _) (jump 40002) le_rfl (LinearChild.top hi)
    le_rfl (LinearChild.top (hi.trans lo)) (cap.trans b.ray_end)
  have eq : Row.motion ((1 : Posn Ground) 1 - (1 : Posn Ground) 0) = moveConst := by
    funext t
    change Row.motion (1-0 : RatFunc Ground) t = _
    simp [Row.motion,moveConst]
  rw [eq] at dr
  refine ⟨⟨r,ar,kr.trans cap,f,hf,dr,(mass_mono T.wt_nn ?_).trans cov⟩⟩
  intro i h
  have le := b.ray_le.trans (((jump 125).grows _).trans b.ray_unit)
  have level : b.starLoss ≤ Child.initial b.rayUnit :=
    WordEst.inv_mono (Regular.p100 (hi.trans (E.grows _)))
      ((Price.budget (show b.rayUnit ≤ jump 11003 b.clock from le_rfl)).trans (jump_order (by decide) _))
  exact ⟨h.1.mono (plane_mono le),h.2.trans_le level⟩

#print axioms anchor_exists
end ConcreteF.Windows.Second
