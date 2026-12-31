import ObliqueStage

/-!
# Concrete exclusion tests for every dilation center, including the endpoints

The same line witness is retained through selection of an affine
law and then selection of a second base center. Only its scalar
test depth, not its required drift, changes with the later window.
-/
open scoped Classical
open ExplicitCurve (E H)
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.BranchGeometry
open ConcreteF.TriEnergy.Residual.FixedField (sites sites_mono frameSize)
open ConcreteF.TriEnergy.Signed (atCore window)
open ConcreteF.JointWindow (Across)
open ConcreteF.Windows.Invariant (probeDepth oneScalar supportDir)
noncomputable section
namespace ConcreteF.Windows.Second
set_option maxHeartbeats 1550000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

variable {T : Table Ground} {x y : ℕ} {a : First T x} (b : Second a y)

theorem tight_line (core : Core T) (p : b.scales.Draw) (t : TripleIndex) :
    ∃ w : b.LineTest p t, w.r ≤ jump 50002 b.clock := by
  have big := b.highCopy
  have cap := b.copy_price
  have d1 : b.copyDepth ≤ Support.pay b.clock := cap.trans (jump_order (by decide) _)
  have low := big.trans d1
  have scale : primeP ≤ jump 10006 b.clock := big.trans (cap.trans (jump_order (by decide) _))
  have q0 : (Support.pay b.clock:ℝ)⁻¹ ≤ Support.precision b.clock :=
    WordEst.inv_mono (Regular.p100 scale) (jump_order (by decide) _)
  have q1 : Support.precision b.clock ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast primeP_prime.pos.trans_le scale)
  have q2 : Support.drift b.clock ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast primeP_prime.pos.trans_le low)
  have count : Fintype.card (Two.Index b.copyDepth) ≤ ExplicitCurve.count (Support.pay b.clock) :=
    ((Support.card_low big cap).trans (jump_order (by decide : 10005 ≤ 40000) _)).trans
      ((Nat.le_succ _).trans (ExplicitCurve.count_ge _))
  have bound : late b.clock ≤ b.boardDepth :=
    (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  let L := vertices b.scales p
  have pts (i) : L i ∈ points b.copyDepth :=
    (mem_points _).mpr ((b.scales.global_short p i).mono ((jump 28).grows b.seedDepth))
  let F := fun i => b.fromSide p t i ∧ b.enriched p t i
  have ok : ∀ i, F i → Support.available (L t.val.1) (L t.val.2.1) (L t.val.2.2)
      b.copyDepth b.boardDepth (T.colors i) := fun _ v => ⟨v.1.1,v.1.2,v.2⟩
  obtain ⟨r,ar,kr,f,unit,joint,cost⟩ := Support.full_witness core (jump 50000) big b.atLine b.atPay
    q0 q1 (le_refl (Support.drift b.clock)) q2 count ((Support.bank _).trans bound)
    b.lateReady.room (pts _) (pts _) (pts _) ok
  refine ⟨⟨r,ar,kr.trans (Support.bank _),f,unit,joint,?_⟩,((jump 50000).grows r).trans (kr.trans (FrameSide.bank _))⟩
  exact le_trans (mass_mono T.wt_nn (fun _ i => ⟨⟨i.1,i.2.1⟩,
    i.2.2.trans_le (Support.low_level big cap)⟩)) (cost.trans (Support.total_loss big cap))

variable {b} {p : b.scales.Draw} {j : TripleIndex}
namespace LineTest
variable (w : b.LineTest p j)

def Tight := w.r ≤ jump 50002 b.clock
def active (i : T.Active) := b.placeOdd p i ∧ b.fromSide p j i ∧ w.High i
def sampleSize := jump 20 w.r

theorem cost (h : w.Tight) : jump 40000 w.r ≤ b.lastDepth :=
  ((jump 40000).mono h).trans (jump_comp (by decide) (by decide))

theorem short : E b.fineSize ≤ w.r := b.fine_to_pay.trans w.low

theorem scalar {c : ℕ} (lo : w.r ≤ c) (hi : c ≤ jump 30000 w.r) (core : Core T) :
    ∃ r : Groundˣ, RatFunc.C r.val ∈ opSet omegaK (probeDepth c) ∧
      window (sites c) 1 r.val ∧
      oneScalar T w.active (b.side p j) r b.testSize b.starLoss := by
  have ac := b.star_room.trans (((E.grows _).trans w.short).trans lo)
  have eq : H 2 ExplicitCurve.identity (E c) ≤ jump 50000 w.r := by
    rw [← jump_eq 2]
    exact ((jump 2).mono (Price.budget hi)).trans (jump_comp (by decide) (by decide))
  have v (i) := opSet_mono _ b.atLine (b.copy_small p i).sec_mem
  have dr := (w.motion _ (v j.val.2.1) (RationalSections.LabelHeight.base_runs _ _)).2
    _ (v j.val.2.2) (RationalSections.LabelHeight.last_runs _ _)
  have sz : primeP ≤ c := w.large.trans lo
  have cd := WordEst.inv_mono (Regular.p100 w.large) lo
  have wd := WordEst.inv_mono (Regular.p100 sz) (E.grows _)
  have n := (E.grows _).trans (b.star_room.trans
    (((E.grows _).trans b.fine_to_pay).trans (b.pay_room.trans b.lateReady.room)))
  have seed : b.scales.d+5+4 ≤ b.testSize :=
    (Nat.add_le_add_right ((jump 28).grows b.seedDepth) 4).trans b.copy_test
  apply Invariant.contract_odd (Q:=b.scales) (p:=p) (j:=j) (n:=late b.clock) core b.highTest
    le_rfl b.error_one ac wd n seed w.unit (dr.weaken (sites_mono lo) cd eq b.line_tight)
  rintro i ⟨odd,⟨tri,side⟩,high⟩
  exact ⟨odd,tri,side,b.error_level.trans high⟩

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
  have sc : Signed.Scales (Row.motion (b.side p j)) (TwoCenter.dilation z) :=
    ⟨by ext1 R; simp [Row.motion],Row.motion_add _,fun u s =>
      mul_inv_eq_iff_eq_mul.mp (TwoCenter.conj_motion _ _ u s)⟩
  exact (mass_mono T.wt_nn (fun _ e => ⟨e.1,tp.trans e.2⟩)).trans
    (ex _ sc f hf ((df _ (opSet_mono _ dep mr)).trans delta))

#print axioms scalar
#print axioms excludes
end LineTest
end ConcreteF.Windows.Second
