import PoleAxisPrice

open scoped Classical
open RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.Motions ConcreteF.Physical
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.TriEnergy.Signed (atCore)
open ConcreteF.JointWindow (Near UnitVector)
open ConcreteF.TwoCenter (dilation)
open RatFunc (C X)
open ExplicitCurve (H)
noncomputable section
open ConcreteF.Windows.Second.LineTest
namespace ConcreteF.Windows.PoleWork.Context
set_option maxHeartbeats 1500000
set_option maxRecDepth 4800
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {T : Table Ground} {x : ℕ} (b : Context T x) (m : Posn Ground)

theorem axis_miss : (Fintype.card (Two.Index b.rayFlat):ℝ)*(6*PoleBudget.precision b.rayUnit) ≤ b.rayError := by
  have big := b.ray_big
  have low := (jump 203).grows b.rayFlat
  have v := (jump 205).grows b.rayFlat
  have bound := PoleBudget.card_low big low
  have high := b.ray_big.trans b.ray_unit
  exact ConcreteF.Windows.Second.ratio_charge high ((jump 205).grows _)
    ((P_le_jump 205 _).trans (jump_twice _ _)) (bound.trans ((jump 205).mono b.ray_unit))
    (by norm_num) (by norm_num)

def onRayAxis (i : T.Active) :=
  FrameSide.event T (m) 1 X 0 b.rayFlat b.rayLast i

structure AxisWindow where
  r : ℕ
  low : (AxisPrice.amount b) ≤ r
  high : jump 20 r ≤ jump 361 b.clock
  f : T.Point → ℝ
  unit : UnitVector T f
  atZero : Near T f (dilation (m 0)) (sites r) (r:ℝ)⁻¹ (jump 20 r) (AxisPrice.requested b)
  atVar : Near T f (dilation (m X)) (sites r) (r:ℝ)⁻¹ (jump 20 r) (AxisPrice.requested b)
  miss : mass T.wt (fun i => b.onRayAxis m i ∧ atCore T f i < (AxisPrice.sideLevel b)) ≤ b.rayError

theorem axis_budget : H 8 (jump 20) (AxisPrice.amount b) ≤ jump 361 b.clock :=
  (Support.higher (by decide : 8 ≤ 20) _).trans (jump_comp (by decide) (by decide))

theorem axis_window_room : b.rayFlat+b.rayFlat+jump 361 b.clock+17 ≤ b.rayLast := by
  have a : b.rayFlat ≤ jump 361 b.clock := b.ray_cap.trans (jump_order (by decide) _)
  have big := Regular.p100 (b.ray_big.trans a)
  exact (show _ ≤ 4*jump 361 b.clock+40 by omega).trans ((RayStage.fit big).trans
    ((P_le_jump 0 _).trans (jump_comp (by decide) (by decide))))

theorem axis_offer (ax : b.Pivot m) (core : Core T) : Nonempty (b.AxisWindow m) := by
  have hm : small omegaK b.rayFlat m := ax.short.mono ((jump 125).grows _)
  have big := b.ray_big
  have cap := b.ray_unit.trans ((jump 203).grows _)
  have scale := big.trans (b.ray_unit.trans ((jump 206).grows _))
  have budget : jump 206 b.rayUnit ≤ (AxisPrice.amount b) :=
    ((jump 206).mono (show b.rayUnit ≤ jump 303 b.clock from le_rfl)).trans (jump_comp (by decide) (by decide))
  have q0 : ((AxisPrice.amount b):ℝ)⁻¹ ≤ PoleBudget.precision b.rayUnit :=
    WordEst.inv_mono (Regular.p100 scale) budget
  have q1 : PoleBudget.precision b.rayUnit ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast primeP_prime.pos.trans_le scale)
  have q2 : (AxisPrice.requested b) ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast primeP_prime.pos.trans_le (AxisPrice.amount_big b))
  have card : Fintype.card (Two.Index b.rayFlat) ≤ ExplicitCurve.count (AxisPrice.amount b) :=
    ((PoleBudget.card_low big cap).trans ((jump_order (by decide : 205 ≤ 206) _).trans budget)).trans
      ((Nat.le_succ _).trans (ExplicitCurve.count_ge _))
  have low : b.rayFlat+b.rayFlat+6+5 ≤ (AxisPrice.amount b) :=
    (show _ ≤ 4*b.rayFlat+40 by omega).trans
      ((RayStage.fit (Regular.p100 big)).trans ((ExplicitCurve.P.mono b.ray_unit).trans ((P_le_jump 206 _).trans budget)))
  have limit : jump 361 b.clock ≤ actionDepth :=
    (jump_order (by decide : 361 ≤ 550) _).trans b.ray_end
  let _ := Support.populated b.rayFlat
  obtain ⟨z,o,hx⟩ := Child.X_points b.rayFlat
  have call := FrameSide.named (T:=T) hm o hx z ConcreteF.Windows.Second.first_off b.axis_window_room
  obtain ⟨r,ar,kr,f,unit,joint,cover⟩ := Confine.collective (jump 20) call
    (F:=b.onRayAxis m) (fun _ _ => FrameSide.pick)
    (big.trans (by omega)) low q0 q1 (le_refl (AxisPrice.requested b)) q2 card
    core.tests core.expand b.axis_budget limit
  have short {v} (hv : v ∈ plane b.rayFlat) := image_depth hm (Finset.mem_image_of_mem m hv)
  refine ⟨⟨r,ar,kr.trans b.axis_budget,f,unit,(joint _ (short z) (last_runs _ _)).1,
    (joint _ (short hx) (base_runs _ _)).1,?_⟩⟩
  exact (mass_mono T.wt_nn (fun _ h => ⟨h.1,h.2.trans_le (PoleBudget.low_level big cap)⟩)).trans
    (cover.trans b.axis_miss)

#print axioms axis_offer
end ConcreteF.Windows.PoleWork.Context
