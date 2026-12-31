import SupportNames

/-!
# All confined rows in a retained draw at the actual depths

The first requested price is at level 10006. It covers all choices
of a naming and a triple of additional labels at this placement.
The new witness permits tests through an adaptive depth at level
50000 and has a coverage threshold fixed before these tests.
-/
open scoped Classical
open RationalSections RationalSections.LabelHeight RationalSections.Compactness
open ExplicitCurve (H E P count)
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.BranchGeometry
open ConcreteF.SecondChart (sec Bdd)
open ConcreteF.TriEnergy.Residual.FixedField (sites)
noncomputable section
namespace ConcreteF.Windows
set_option maxHeartbeats 1350000
set_option maxRecDepth 5000
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

namespace Support
def pay (c : ℕ) := jump 40000 c
def precision (c : ℕ) := ((jump 10006 c : ℕ):ℝ)⁻¹
def drift (c : ℕ) := ((pay c:ℕ):ℝ)⁻¹
def level (c : ℕ) := ((jump 10008 c:ℕ):ℝ)⁻¹

variable {D c : ℕ}

theorem card_low (big : primeP ≤ D) (cap : D ≤ jump 10003 c) :
    Fintype.card (Two.Index D) ≤ jump 10005 c := by
  have h := Regular.p100 big
  have k := (Nat.le_mul_of_pos_right (Fintype.card (Two.Index D))
    (by omega : 0 < D)).trans (Two.count h)
  have b : P D ≤ jump 10004 c :=
    ((P.mono cap).trans (P_le_jump 10003 _)).trans (jump_twice 10003 _)
  exact k.trans (((P.mono b).trans (P_le_jump 10004 _)).trans (jump_twice 10004 _))

theorem total_loss (big : primeP ≤ D) (cap : D ≤ jump 10003 c) :
    (Fintype.card (Two.Index D):ℝ)*(6*precision c) ≤ localLoss/4 := by
  have h := card_low big cap
  let y := jump 10005 c
  have l : primeP ≤ y := big.trans (cap.trans (jump_order (by decide) _))
  have a := Regular.p100 l
  have b : 6 ≤ y := by omega
  have p : (Fintype.card (Two.Index D)*6)*y ≤ jump 10006 c := by
    apply le_trans _ ((P_le_jump 10005 _).trans (jump_twice 10005 c))
    have f : Fintype.card (Two.Index D)*6 ≤ 10*y := by change _ ≤ y at h; omega
    exact (Nat.mul_le_mul_right _ f).trans (WordEst.extra a)
  have cut : ((Fintype.card (Two.Index D):ℝ)*6)*y ≤ jump 10006 c := by exact_mod_cast p
  have hp : (0:ℝ) < y := Nat.cast_pos.mpr (by omega)
  have lp : y ≤ jump 10006 c := jump_order (by decide) _
  have pp : (0:ℝ) < jump 10006 c := hp.trans_le (Nat.cast_le.mpr lp)
  have hand : (Fintype.card (Two.Index D):ℝ)*(6*precision c) ≤ (y:ℝ)⁻¹ := by
    rw [precision,← mul_assoc,←div_eq_mul_inv,←one_div,div_le_div_iff₀ pp hp,one_mul]
    exact cut
  exact hand.trans ((Child.loss_low l).trans (by norm_num [Child.loss,localLoss]))

theorem low_level (big : primeP ≤ D) (cap : D ≤ jump 10003 c) :
    level c ≤ Confine.finalLevel (precision c) / Fintype.card (Two.Index D) := by
  let t := jump 10006 c
  have h : primeP ≤ t := big.trans (cap.trans (jump_order (by decide) _))
  have l := Regular.p100 h
  have unit : precision c ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast primeP_prime.pos.trans_le h)
  have p := (Confine.rates h (le_refl (precision c)) unit
    (le_refl (precision c)) unit).2.2
  have u : E t ≤ jump 10007 c := (E_le_jump 10006 _).trans (jump_twice _ _)
  let m := Fintype.card (Two.Index D)
  have many : m ≤ jump 10007 c := (card_low big cap).trans (jump_order (by decide) _)
  have k : 100 ≤ jump 10007 c := l.trans ((E.grows _).trans u)
  have size : E t*m ≤ jump 10008 c :=
    (Nat.mul_le_mul u many).trans ((show jump 10007 c * jump 10007 c ≤ P (jump 10007 c)
      by rw [← sq]; exact Row.Sc.pow_le_P k (by decide)).trans
      ((P_le_jump 10007 _).trans (jump_twice _ _)))
  let _ := populated D
  have pos : 0 < E t*m := Nat.mul_pos (primeP_prime.pos.trans_le (h.trans (E.grows _))) Fintype.card_pos
  refine (inv_anti₀ (Nat.cast_pos.mpr pos) (Nat.cast_le.mpr size)).trans ?_
  rw [Nat.cast_mul,mul_inv,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right p (by positivity)

theorem higher {i j : ℕ} (h : i ≤ j) (y : ℕ) : H i (jump j) y ≤ jump (j+1) y := by
  rw [jump_eq, jump_eq]
  have p := ExplicitCurve.levels_mono h (H j ExplicitCurve.identity) y
  have m := ExplicitCurve.repeat_level (H j) (ExplicitCurve.srefl ExplicitCurve.identity)
    (ExplicitCurve.two_le_count y) y
  exact p.trans m

theorem bank (c : ℕ) : H 8 (jump 50000) (pay c) ≤ late c :=
  (higher (by decide : 8 ≤ 50000) _).trans
    (jump_comp (by decide : 50001 < 70000) (by decide : 40000 < 70000))

end Support

namespace Second
variable {T : Table Ground} {x y : ℕ} {a : First T x} (b : Second a y)

def lineDepth := jump 20000 b.clock
theorem highCopy : primeP ≤ b.copyDepth := b.seed_large.trans ((jump 28).grows _)
theorem atLine : b.copyDepth+2 ≤ b.lineDepth :=
  (Nat.add_le_add b.copy_price (by decide : 2 ≤ 9)).trans
    (RayStage.prep b.large (by decide : 10003 < 20000))
theorem atPay : b.lineDepth+5 ≤ Support.pay b.clock :=
  (Nat.add_le_add (le_refl _) (by decide : 5 ≤ 9)).trans
    (RayStage.prep b.large (by decide : 20000 < 40000))

def location (p : b.scales.Draw) (t : TripleIndex) := label b.scales p t.val.2.1

/-- Functions along the actual supporting line. The window fixes the
precision before the later displacement tests are made. -/
structure LineTest (p : b.scales.Draw) (t : TripleIndex) where
  r : ℕ
  low : Support.pay b.clock ≤ r
  price : jump 50000 r ≤ late b.clock
  f : T.Point → ℝ
  unit : JointWindow.UnitVector T f
  motion : Confine.Joint T f (sites r) (r:ℝ)⁻¹ b.lineDepth (jump 50000 r)
    (Support.drift b.clock) (b.location p t) (b.side p t)
  cover : mass T.wt (fun i => b.fromSide p t i ∧ b.enriched p t i ∧
    f (row T T.core i) < Support.level b.clock) ≤ localLoss/4

theorem line_test (core : Core T) (p : b.scales.Draw) (t : TripleIndex) :
    Nonempty (b.LineTest p t) := by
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
  refine ⟨⟨r,ar,kr.trans (Support.bank _),f,unit,joint,?_⟩⟩
  exact le_trans (mass_mono T.wt_nn (fun _ i => ⟨⟨i.1,i.2.1⟩,
    i.2.2.trans_le (Support.low_level big cap)⟩)) (cost.trans (Support.total_loss big cap))

end Second
#print axioms Support.low_level
#print axioms Support.total_loss
#print axioms Second.line_test
end ConcreteF.Windows
