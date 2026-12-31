import FlatCopies

/-!
# The two possible wrong orderings

Choose the wrong endpoint as the first vertex. Keep the old first
vertex last so that the side between 1 and X has the same direction
Q in both new charts. The previous transverse estimate forces an exit
from the horizontal side. This yields all three second copies there.
-/
open scoped Classical
open RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.Physical ConcreteF.TriEnergy ConcreteF.BranchGeometry
open ConcreteF.SecondChart (Bdd Good gT Ordered)
open ConcreteF.Child (loss)
noncomputable section
namespace ConcreteF.Windows.Second
set_option maxHeartbeats 1500000
set_option maxRecDepth 4800
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

def pivot (j : TripleIndex) (k : Bool) :=
  if k then rotated (transposed j) else rotated (rotated j)

theorem pivot_last (j : TripleIndex) (k : Bool) : (pivot j k).val.2.2 = j.val.1 := by
  cases k <;> rfl

variable {T : Table Ground} {x y : ℕ} {a : First T x} (b : Second a y)

def startChild := jump 102 b.copyDepth
def flatDepth := jump 28 b.startChild

theorem start_cap : b.startChild ≤ jump 10004 b.clock :=
  ((jump 102).mono b.copy_price).trans (jump_comp (by decide) (by decide))

theorem flat_cap : b.flatDepth ≤ jump 10005 b.clock :=
  ((jump 28).mono b.start_cap).trans (jump_comp (by decide) (by decide))

theorem flat_paid : b.flatDepth ≤ actionDepth :=
  b.flat_cap.trans ((jump_order (by decide : 10005 ≤ 40000) _).trans
    (b.pay_room.trans b.lateReady.room))

theorem start_large : primeP ≤ b.startChild := b.highCopy.trans ((jump 102).grows _)

theorem pivot_price (p : b.scales.Draw) (j : TripleIndex) :
    Motions.small omegaK b.startChild (gT (b.scales.good p j)) :=
  (SecondChart.small_gT (b.scales.good p j) (b.copy_small p _) (b.copy_small p _)
    (b.copy_small p _)).mono ((Child.cheap_chart b.highCopy).trans (jump_order (by decide) _))

theorem pivot_skew (p : b.scales.Draw) (j : TripleIndex) (k : Bool) :
    Crossed.skew (sideM (vertices b.scales p (pivot j k).val.2.1)
      (vertices b.scales p (pivot j k).val.2.2)) (vertices b.scales p j.val.2.1)
      (vertices b.scales p j.val.2.2) ≠ 0 := by
  cases k
  · exact Crossed.left (b.scales.good p j)
  exact Crossed.right (b.scales.good p j)

theorem pivot_fourth (p : b.scales.Draw) (j : TripleIndex) (k : Bool) :
    gT (b.scales.good p (pivot j k)) RatFunc.X = gT (b.scales.good p j) RatFunc.X := by
  rw [SecondChart.gT_X,SecondChart.gT_X]
  have h := b.scales.good p j
  cases k
  · exact h.swap_left.fourth_swap_right.trans h.fourth_swap_left
  exact h.fourth_swap_ends

variable {b} {p : b.scales.Draw} {j : TripleIndex}
namespace LineTest
variable (w : b.LineTest p j)

def shifted (k : Bool) (i : T.Active) :=
  Wrong w i ∧ ordered b.scales T p (pivot j k) i

theorem choose (core : Core T) {i : T.Active} (pos : 0 < T.wt i) (e : Wrong w i) :
    ∃ k, w.shifted k i := by
  have m := b.scales.global_short p
  have law := core.law.quartets T.wt_nn i pos
  have h := b.scales.good p j
  rcases SecondChart.pick_ops h law b.scales.enough14 (m j.val.1) (m j.val.2.1)
    (m j.val.2.2) e.2.1.1 with good|left|right
  · exfalso
    apply e.2.2.2.2
    rw [SecondChart.gT_X]
    exact good.2.2
  · refine ⟨false,e,left.1.swap_right,?_,?_⟩
    · exact tricolor_rotated b.scales T p (rotated j) i
        (tricolor_rotated b.scales T p j i e.2.1.1)
    exact (congrArg (T.colors i) left.1.fourth_swap_right).trans left.2.2
  exact ⟨true,e,right⟩

def ready (k : Bool) (i : T.Active) :=
  w.shifted k i ∧ Child.off (b.childColors p (pivot j k) i) b.startChild ∧
    Doubles (plane b.flatDepth) (b.childColors p (pivot j k) i)

theorem to_ready (core : Core T) (k : Bool) :
    mass T.wt (fun i => w.shifted k i ∧ ¬w.ready k i) ≤ 16*loss := by
  have h := b.scales.good p (pivot j k)
  have off := w.missed core h (b.copy_small p _) (b.copy_small p _) (b.copy_small p _)
    (b.pivot_skew p j k) (Child.base_limit b.copyDepth)
  have dou := (Two.from_marker core b.start_large (b.pivot_price p (pivot j k)) b.flat_paid).trans
    (Child.loss_low b.start_large)
  refine le_trans (mass_mono T.wt_nn ?_) ((mass_or T.wt_nn off dou).trans_eq (by ring))
  rintro i ⟨s,no⟩
  have seen := SecondChart.Ordered.normalized s.2
  by_cases q : Child.off (b.childColors p (pivot j k) i) b.startChild
  · exact .inr ⟨seen,q,fun v => no ⟨s,q,v⟩⟩
  exact .inl ⟨s.1.2.1,s.1.2.2.2.1,seen,q⟩

theorem from_ready (core : Core T) (h : ∀ k, mass T.wt (w.ready k) ≤ 16*loss) :
    mass T.wt (Wrong w) ≤ localLoss/8 := by
  have up (k) : mass T.wt (w.shifted k) ≤ 32*loss := by
    refine le_trans (mass_mono T.wt_nn ?_)
      ((mass_or T.wt_nn (w.to_ready core k) (h k)).trans_eq (by ring))
    intro i hi
    by_cases e : w.ready k i
    · exact .inr e
    exact .inl ⟨hi,e⟩
  refine le_trans (Pencil.mass_pos T.wt_nn (fun _ v => w.choose core v))
    ((mass_exists_le _ T.wt_nn w.shifted).trans ?_)
  refine (Finset.sum_le_sum (fun k _ => up k)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_bool,nsmul_eq_mul]
  norm_num [localLoss,loss]

#print axioms choose
#print axioms to_ready
#print axioms from_ready
end LineTest
end ConcreteF.Windows.Second
