import FlatRegular

/-!
# Regular certificates in the two wrong charts have small mass

Each normalized horizontal shift is transverse to the old line. Thus
its finite sample has disjoint translates on each of the four possible
colors at the fixed left endpoint.
-/
open scoped Classical
open RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.Physical ConcreteF.TriEnergy ConcreteF.BranchGeometry
open ConcreteF.SecondChart (Bdd Good gT sec)
open ConcreteF.Child (loss lp ltop)
open ConcreteF.TriEnergy.Signed (atCore)
noncomputable section
namespace ConcreteF.Windows

namespace FrameSide

variable {T : Table Ground} {m : Posn Ground} {u : ℕ} (v : Supply T m u)

theorem Supply.bound (big : primeP ≤ u) {F : T.Active → Prop} {c : Fin 4} {y : RatFunc Ground}
    (ban : Transverse.Avoid T F y (m 1-m 0) c (jump 8 u+1)) :
    mass T.wt (fun i => F i ∧ tau u ≤ atCore T v.f i) ≤ loss := by
  have l : 0 < tau u := inv_pos.mpr
    (Nat.cast_pos.mpr (primeP_prime.pos.trans_le (big.trans (ExplicitCurve.E.grows _))))
  have act := ChildSide.no_return (Child.reps_pos lp l) F (Row.motion (m 1-m 0) ∘ v.scalars)
    v.unit l (Child.returns_bound lp ltop l) v.move
  exact (mass_mono T.wt_nn (fun i h =>
    ⟨Transverse.disjoint ban v.scalars v.inj v.short i h.1,h.2⟩)).trans act

end FrameSide

namespace Second
set_option maxHeartbeats 1200000
set_option maxRecDepth 4400
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

variable {T : Table Ground} {x y : ℕ} {a : First T x} (b : Second a y)
    (p : b.scales.Draw) (j : TripleIndex) (k : Bool) {u : ℕ}

def flatChart := gT (b.scales.good p (pivot j k))

theorem flat_direction :
    b.flatChart p j k 1 - b.flatChart p j k 0 =
    label b.scales p j.val.1 - label b.scales p (pivot j k).val.2.1 := by
  rw [flatChart,SecondChart.gT_one,SecondChart.gT_zero]
  cases k <;> rfl

theorem avoids : ¬ runs 0 (b.side p j) (b.flatChart p j k 1 - b.flatChart p j k 0) := by
  rw [b.flat_direction]
  rintro ⟨r,e⟩
  apply ManyPole.not_on (b.scales.good p j)
  have f := sub_eq_iff_eq_add.mp e
  cases k
  · refine ⟨r+1,?_⟩
    rw [map_add,map_one]
    change label b.scales p j.val.1 = label b.scales p j.val.2.1 +
      (RatFunc.C r+1)*(label b.scales p j.val.2.2-label b.scales p j.val.2.1)
    change label b.scales p j.val.1 - label b.scales p j.val.2.2 =
      0 + RatFunc.C r * (label b.scales p j.val.2.2-label b.scales p j.val.2.1) at e
    linear_combination e
  · exact ⟨r,by rw [zero_add,add_comm] at f; exact f⟩

theorem cert_small (core : Core T) (early : b.startChild ≤ u)
    (paid : jump 8 u+3 ≤ b.boardDepth) :
    mass T.wt (fun i => b.fromSide p j i ∧ Cert (plane u) (b.childColors p (pivot j k) i)) ≤
      5*loss := by
  have big := b.start_large.trans early
  have lo := ((jump 102).grows b.copyDepth).trans early
  have j8 : b.copyDepth+9 ≤ jump 8 u :=
    (Nat.add_le_add_right lo 9).trans ((SecondChart.plus_nine (Regular.p100 big)).trans (P_le_jump _ _))
  have e := (Nat.le_add_right _ _).trans (paid.trans b.lateReady.room)
  have hm : Motions.small omegaK u (b.flatChart p j k) :=
    (b.pivot_price p (pivot j k)).mono early
  obtain ⟨v⟩ := FrameSide.supply core big hm e
  have sg : b.seedDepth ≤ b.copyDepth := (jump 28).grows b.seedDepth
  have h (l) : label b.scales p l ∈ opSet omegaK (jump 8 u) :=
    opSet_mono _ (by omega : b.copyDepth+2 ≤ jump 8 u) (b.copy_small p l).sec_mem
  have cost : b.flatChart p j k 1 - b.flatChart p j k 0 ∈ opSet omegaK (jump 8 u+1) := by
    rw [b.flat_direction]; exact opSet_sub (h _) (h _)
  have lin : isSection (b.flatChart p j k 1-b.flatChart p j k 0) := by
    rw [b.flat_direction]; exact isSection.sub ⟨_,_,rfl⟩ ⟨_,_,rfl⟩
  let F := fun c i => b.named p j c i ∧ FrameSide.tau u ≤ atCore T v.f i
  have each (c) : mass T.wt (F c) ≤ loss :=
    v.bound big (b.negative p j (by omega) paid cost lin (b.avoids p j k) c)
  have high : mass T.wt (fun i => ∃ c, F c i) ≤ 4*loss := by
    refine (mass_exists_le _ T.wt_nn F).trans ((Finset.sum_le_sum (fun c _ => each c)).trans_eq ?_)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  refine (mass_mono T.wt_nn ?_).trans ((mass_or T.wt_nn v.miss high).trans_eq (by ring))
  rintro i ⟨side,cert⟩
  rcases lt_or_ge (v.f (row T T.core i)) (FrameSide.tau u) with low|hi
  · exact .inl ⟨cert,low⟩
  exact .inr ⟨_,⟨side,rfl⟩,hi⟩

#print axioms cert_small
end Second
end ConcreteF.Windows
