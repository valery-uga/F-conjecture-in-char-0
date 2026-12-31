import LinearAnchor

open scoped Classical
open ExplicitCurve (E H)
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.BranchGeometry
open ConcreteF.TriEnergy.Residual.FixedField (sites sites_mono frameSize)
open ConcreteF.TriEnergy.Signed (atCore window)
open ConcreteF.JointWindow (Across)
open ConcreteF.Windows.Invariant (probeDepth oneScalar supportDir)
noncomputable section
open ConcreteF.Windows.Second.LineTest
namespace ConcreteF.Windows.Second.RayAnchor
set_option maxHeartbeats 1500000
set_option maxRecDepth 4800
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {T : Table Ground} {x y : ℕ} {a : First T x} {b : Second a y}
open ConcreteF.Physical
variable (w : b.RayAnchor)

def active (i : T.Active) := Cert (plane x) (T.colors i) ∧ b.starLoss ≤ atCore T w.f i
def sampleSize := jump 20 w.r
theorem large : primeP ≤ w.r := b.highFine.trans (((E.grows _).trans b.fine_to_pay).trans w.low)
theorem short : E b.fineSize ≤ w.r := b.fine_to_pay.trans w.low
theorem cost : jump 40000 w.r ≤ b.rayLast :=
  (jump_order (by decide : 40000 ≤ 40002) _).trans w.upper

theorem scalar {c : ℕ} (lo : w.r ≤ c) (hi : c ≤ jump 30000 w.r) (core : Core T) :
    ∃ r : Groundˣ, RatFunc.C r.val ∈ opSet omegaK (probeDepth c) ∧
      window (sites c) 1 r.val ∧ oneScalar T w.active 1 r b.testSize b.starLoss := by
  have ac := b.star_room.trans (((E.grows _).trans w.short).trans lo)
  have eq : H 2 ExplicitCurve.identity (E c) ≤ jump 40002 w.r := by
    rw [← jump_eq 2]
    exact ((jump 2).mono (Price.budget hi)).trans (jump_comp (by decide) (by decide))
  have sz : primeP ≤ c := w.large.trans lo
  have cd := WordEst.inv_mono (Regular.p100 w.large) lo
  have wd := WordEst.inv_mono (Regular.p100 sz) (E.grows _)
  have n := (E.grows _).trans (b.star_room.trans
    (((E.grows _).trans b.fine_to_pay).trans (b.pay_room.trans b.lateReady.room)))
  have seed : x+2 ≤ b.testSize :=
    (Nat.add_le_add b.ray_le (by decide : 2 ≤ 9)).trans
      (RayStage.prep b.large (by decide : 11001 < 20000))
  obtain ⟨r,mr,mw,ex⟩ := Invariant.contract_regular core b.highTest le_rfl b.error_one ac wd n seed
    w.unit (w.motion.weaken (sites_mono lo) cd eq b.line_tight)
  exact ⟨r,mr,mw, fun D sc f hf df => (ex D sc f hf df).trans
    (div_le_self b.error_pos.le (by norm_num))⟩

theorem excludes (core : Core T) (z : RatFunc Ground) :
    ObliqueFreq.Excludes T w.active z w.sampleSize (1/64) b.starLoss := by
  obtain ⟨r,mr,_,ex⟩ := w.scalar le_rfl ((jump 30000).grows _) core
  have dep : probeDepth w.r ≤ w.sampleSize :=
    (ObliqueMixed.depth_paid w.large).trans (jump_order (by decide) _)
  have delta : (w.sampleSize:ℝ)⁻¹ ≤ (Invariant.drift (frameSize b.testSize))^2 :=
    (WordEst.inv_mono (Regular.p100 b.highFine)
      (((E.grows _).trans w.short).trans ((jump 20).grows _))).trans
      ((show b.fine ≤ 4*b.fine by linarith only [b.fine_pos]).trans b.fine_allowance)
  have tp : b.starLoss ≤ 1/64 :=
    (Child.loss_low b.highTest).trans (by norm_num [Child.loss])
  intro f hf df
  have sc : Signed.Scales (Row.motion (1 : RatFunc Ground)) (TwoCenter.dilation z) :=
    ⟨by ext1 R; simp [Row.motion],Row.motion_add _,fun u s =>
      mul_inv_eq_iff_eq_mul.mp (TwoCenter.conj_motion _ _ u s)⟩
  exact (mass_mono T.wt_nn (fun _ e => ⟨e.1,tp.trans e.2⟩)).trans
    (ex _ sc f hf ((df _ (opSet_mono _ dep mr)).trans delta))

def laterInput := jump 40 w.r
theorem sample_big : primeP ≤ w.sampleSize := w.large.trans ((jump 20).grows _)
theorem sample_next : jump 10 w.sampleSize ≤ w.laterInput :=
  jump_comp (by decide : 10 < 40) (by decide : 20 < 40)
theorem above_later : E b.fineSize ≤ w.laterInput := w.short.trans ((jump 40).grows _)
theorem above_fee : b.feeSize ≤ w.laterInput :=
  (jump_order (by decide : 16000 ≤ 30000) _).trans ((E.grows _).trans w.above_later)
theorem target_input : (w.laterInput:ℝ)⁻¹ ≤ b.target :=
  WordEst.inv_mono (Regular.p100 (b.highFine.trans (E.grows _))) w.above_later
theorem later_bound  : jump 100 w.laterInput ≤ b.rayLast :=
  (jump_comp (by decide : 100 < 40000) (by decide : 40 < 40000)).trans w.cost
theorem affine_bound  : jump 10 w.sampleSize ≤ b.rayLast :=
  w.sample_next.trans (((jump 100).grows _).trans (w.later_bound))

theorem after_new {q : ℕ}  (up : q ≤ jump 32 w.laterInput) :
    E (jump 20 q) ≤ b.rayLast ∧ q ≤ jump 30000 w.r := by
  have e : jump 20 q ≤ jump 35 w.laterInput :=
    ((jump 20).mono up).trans (jump_comp (by decide) (by decide))
  exact ⟨((Price.budget e).trans (jump_order (by decide) _)).trans (w.later_bound),
    up.trans (jump_comp (by decide) (by decide))⟩

#print axioms after_new
end RayAnchor
end ConcreteF.Windows.Second
