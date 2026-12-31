import ObliquePrice

/-!
# Endpoint dilations for the two returns

The same witness works for every choice of the extra points on the
side between 0 and X. Its required motion accuracy has already been
fixed. The returned window precedes the choice of the affine sample.
-/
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
namespace ConcreteF.Windows.Second
set_option maxHeartbeats 1400000
set_option maxRecDepth 4450
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

variable {T : Table Ground} {x y : ℕ} {a : First T x} (b : Second a y)
    (p : b.scales.Draw) (j : TripleIndex) (k : Bool)

theorem first_off : ¬runs (X:RatFunc Ground) (0-X) 1 := by
  rintro ⟨c,e⟩
  have f := congrArg (sub (1:Groundˣ) (1:Ground)) e
  simp only [map_add,map_mul,map_sub,sub_var,sub_const,map_zero,map_one,Units.val_one,one_mul] at f
  have m : C c = 1 := by linear_combination f-e
  rw [m,one_mul,add_sub_cancel] at e
  exact one_ne_zero e

def onAxis (i : T.Active) :=
  FrameSide.event T (b.flatChart p j k) 1 X 0 b.flatDepth b.lastDepth i

structure ReturnWindow where
  r : ℕ
  low : b.amount ≤ r
  high : jump 20 r ≤ jump 14001 b.clock
  f : T.Point → ℝ
  unit : UnitVector T f
  atZero : Near T f (dilation (b.flatChart p j k 0)) (sites r) (r:ℝ)⁻¹ (jump 20 r) b.requested
  atVar : Near T f (dilation (b.flatChart p j k X)) (sites r) (r:ℝ)⁻¹ (jump 20 r) b.requested
  miss : mass T.wt (fun i => b.onAxis p j k i ∧ atCore T f i < b.sideLevel) ≤ Child.loss

theorem return_budget : H 8 (jump 20) b.amount ≤ jump 14001 b.clock :=
  (Support.higher (by decide : 8 ≤ 20) _).trans (jump_comp (by decide) (by decide))

theorem window_room : b.flatDepth+b.flatDepth+jump 14001 b.clock+17 ≤ b.lastDepth := by
  have a : b.flatDepth ≤ jump 14001 b.clock := b.flat_cap.trans (jump_order (by decide) _)
  have big := Regular.p100 (b.flat_large.trans a)
  exact (show _ ≤ 4*jump 14001 b.clock+40 by omega).trans ((RayStage.fit big).trans
    ((P_le_jump 0 _).trans (jump_comp (by decide) (by decide))))

theorem return_offer (core : Core T) : Nonempty (b.ReturnWindow p j k) := by
  let m := b.flatChart p j k
  have hm : small omegaK b.flatDepth m := (b.pivot_price p (pivot j k)).mono b.to_flat
  have big := b.flat_large
  have cap := (jump 10003).grows b.flatDepth
  have scale := big.trans ((jump 10006).grows _)
  have budget : jump 10006 b.flatDepth ≤ b.amount :=
    ((jump 10006).mono b.flat_cap).trans (jump_comp (by decide) (by decide))
  have q0 : (b.amount:ℝ)⁻¹ ≤ Support.precision b.flatDepth :=
    WordEst.inv_mono (Regular.p100 scale) budget
  have q1 : Support.precision b.flatDepth ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast primeP_prime.pos.trans_le scale)
  have q2 : b.requested ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast primeP_prime.pos.trans_le b.amount_big)
  have card : Fintype.card (Two.Index b.flatDepth) ≤ ExplicitCurve.count b.amount :=
    ((Support.card_low big cap).trans ((jump_order (by decide : 10005 ≤ 10006) _).trans budget)).trans
      ((Nat.le_succ _).trans (ExplicitCurve.count_ge _))
  have low : b.flatDepth+b.flatDepth+6+5 ≤ b.amount :=
    (show _ ≤ 4*b.flatDepth+40 by omega).trans
      ((RayStage.fit (Regular.p100 big)).trans ((P_le_jump 10006 _).trans budget))
  have limit : jump 14001 b.clock ≤ actionDepth :=
    (jump_order (by decide : 14001 ≤ 69000) _).trans b.end_price
  let _ := Support.populated b.flatDepth
  obtain ⟨z,o,hx⟩ := Child.X_points b.flatDepth
  have call := FrameSide.named (T:=T) hm o hx z first_off b.window_room
  obtain ⟨r,ar,kr,f,unit,joint,cover⟩ := Confine.collective (jump 20) call
    (F:=b.onAxis p j k) (fun _ _ => FrameSide.pick)
    (big.trans (by omega)) low q0 q1 (le_refl b.requested) q2 card
    core.tests core.expand b.return_budget limit
  have short {v} (hv : v ∈ plane b.flatDepth) := image_depth hm (Finset.mem_image_of_mem m hv)
  refine ⟨⟨r,ar,kr.trans b.return_budget,f,unit,(joint _ (short z) (last_runs _ _)).1,
    (joint _ (short hx) (base_runs _ _)).1,?_⟩⟩
  exact (mass_mono T.wt_nn (fun _ h => ⟨h.1,h.2.trans_le (Support.low_level big cap)⟩)).trans
    (cover.trans (Support.tight big cap))

#print axioms return_offer
end ConcreteF.Windows.Second
