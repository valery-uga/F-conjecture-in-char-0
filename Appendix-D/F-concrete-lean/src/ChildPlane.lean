import ChildSideApplied
import ChildOff
import ChildBase
import LocalGeometry

/-!
# The regular second plane at the fixed depth

The absence of the two types of mark has total mass at most
30 times 2^(-50) on the regular parent. A nonconstant endpoint color
and a horizontal repeat of X give all three exits in the child.
The proof is uniform in the chosen ordered tricolored triangle.
-/
open scoped Classical
open ExplicitCurve (E P)
open RationalSections RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.Windows ConcreteF.Physical ConcreteF.TriEnergy
open ConcreteF.SecondChart (Good Bdd gT)
noncomputable section
namespace ConcreteF.Child
set_option maxHeartbeats 1000000
set_option maxRecDepth 4900
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

variable {T : Table Ground} {u D : ℕ} {x y z : Pt Ground}

theorem all_names (core : Core T) (big : primeP ≤ u)
    (room : jump 102 u ≤ actionDepth)
    (h : Good x y z) (hx : Bdd omegaK u x) (hy : Bdd omegaK u y) (hz : Bdd omegaK u z) :
    Invariant T (gT h) u := by
  intro p
  have m := (SecondChart.small_gT h hx hy hz).mono (cheap_chart big)
  obtain ⟨f,fp,r,n,cov,dr⟩ := Witness.obtain_base samples_big (samples_le big) m
    ((base_limit u).trans room) core.tests core.expand p
  refine ⟨f,⟨fp,fun i => (r i).1,fun i => (r i).2,n⟩,?_,dr⟩
  change mass T.wt (fun i => Witness.event T (gT h) (E (P (jump 100 u))) p i ∧
    f (row T T.core i) < 1/(16*(sampleN:ℝ)^4)) ≤ loss/2
  exact cov.trans_eq (by rw [loss,sampleN,Nat.cast_pow,Nat.cast_ofNat,one_div])

theorem second_plane (core : Core T) (big : primeP ≤ u)
    (h : Good x y z) (hx : Bdd omegaK u x) (hy : Bdd omegaK u y) (hz : Bdd omegaK u z)
    (grow : jump 102 u ≤ D) (paid : D ≤ actionDepth) :
    mass T.wt (fun i => Cert (plane u) (T.colors i) ∧
      seen {0,1,RatFunc.X} (T.colors i ∘ gT h) ∧
      ¬Weak (plane D) (T.colors i ∘ gT h)) ≤ localLoss := by
  have room := grow.trans paid
  have a := horizontal core big ((jump_order (by decide : 100 ≤ 102) _).trans room)
    h hx hy hz (all_names core big room h hx hy hz) ((base_limit u).trans grow)
  have b := ChildSide.nonhorizontal core big ((jump_order (by decide : 24 ≤ 102) _).trans room)
    h hx hy hz ((jump_order (by decide) _).trans grow)
  refine le_trans (mass_mono T.wt_nn ?_) ((mass_or T.wt_nn a b).trans
    (by norm_num [loss,localLoss]))
  rintro i ⟨cert,active,fail⟩
  by_cases e : off (T.colors i ∘ gT h) D
  · exact .inr ⟨cert,active,fun hz => fail (positive le_rfl active e hz)⟩
  exact .inl ⟨cert,active,e⟩

#print axioms all_names
#print axioms second_plane
end ConcreteF.Child

namespace ConcreteF.Windows.Second
set_option maxHeartbeats 1400000
set_option maxRecDepth 4500
variable {T : Table Ground} {x y : ℕ} {a : First T x} {b : Second a y}
    {p : b.scales.Draw} {t : TripleIndex}

theorem BranchLists.second_estimate (z : b.BranchLists p t) (core : Core T)
    (later : jump 102 z.parentDepth ≤ z.childDepth) :
    mass T.wt z.secondFailure ≤ localLoss := by
  have low : b.scales.d+5 ≤ z.parentDepth := by
    have h := z.lo
    unfold lowerPlane boardDepth BranchGeometry.depthOf at h
    omega
  have hq := b.scales.big.trans ((Nat.le_add_right _ 5).trans low)
  have sz (i) := (b.scales.global_short p i).mono low
  have g := Child.second_plane core hq (b.scales.good p t)
    (sz t.val.1) (sz t.val.2.1) (sz t.val.2.2) later
    (z.childRoom.trans (outer_paid (a := a)))
  refine le_trans (mass_mono T.wt_nn ?_) g
  rintro i ⟨_,order,cert,miss⟩
  exact ⟨cert,SecondChart.Ordered.normalized order,miss⟩

theorem scheduled_second (core : Core T) (h : b.Early)
    (p : b.scales.Draw) (t : TripleIndex) :
    mass T.wt (b.scheduled h p t).secondFailure ≤ localLoss :=
  (b.scheduled h p t).second_estimate core
    (jump_comp (by decide : 102 < 250000) (by decide : 150000 < 250000))

#print axioms BranchLists.second_estimate
#print axioms scheduled_second
end ConcreteF.Windows.Second
