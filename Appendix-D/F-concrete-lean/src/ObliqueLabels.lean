import ObliqueSamples

/-!
# Assigning the additional representatives of the last side

In the reordered chart, the first two endpoint colors are named
2 at X and 3 at 0. Each additional occurrence of those colors lies
on k X and its coefficient is its slope. The label at 1 has color 1.
-/
open scoped Classical
open RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.Physical
open ConcreteF.SecondChart (sec seen_three)
open ConcreteF.ObliqueFreq (named)
open ConcreteF.TriEnergy.Signed (atCore)
open RatFunc (C X)
noncomputable section
namespace ConcreteF.Windows.Second
set_option maxHeartbeats 1050000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

variable {T : Table Ground} {x y : ℕ} {a : First T x} {b : Second a y}
    {p : b.scales.Draw} {j : TripleIndex} {k : Bool} {i : T.Active}

theorem on_axis {v : Pt Ground} (r : runs X (0-X) (sec v)) : sec v = C v.1 * X := by
  obtain ⟨a,e⟩ := r
  have z : sec v = sec (1-a,0) := by
    rw [e]
    simp only [sec,lin,map_sub,map_one,map_zero]
    ring
  have eq := Two.sec_injective z
  rw [eq]
  simp [sec,lin]

namespace LineTest
variable (w : b.LineTest p j)

theorem axis (e : w.lastSide k i) : b.onAxis p j k i := by
  have tr := SecondChart.Ordered.normalized e.1.1.1.2
  let m := b.flatChart p j k
  have order : seen ({1,X,0}:Finset (RatFunc Ground)) (T.colors i ∘ m) := by
    rw [show ({1,X,0}:Finset (RatFunc Ground)) = {0,1,X} by ext; simp; tauto]
    exact tr
  exact ⟨order,e.1.1.2.2,fun ex => e.2 (ex.symm RatFunc.X_ne_zero)⟩

theorem high_active (e : w.lastSide k i) : w.active i := by
  have u := e.1.1.1.1
  exact ⟨u.1,u.2.1,u.2.2.2.1⟩

def listed (k : Bool) (s : Two.Index b.flatDepth) (i : T.Active) :=
  w.labelled k s.1 s.2.2.2.val.1 s.2.2.1.val.1 i

theorem assign (e : w.lastSide k i) : ∃ s, w.listed k s i := by
  have ev := w.axis e
  obtain ⟨s,_,c1,cX,c0,neX,ne0,hX,h0⟩ := FrameSide.pick ev
  have z := (w.high_active e)
  have inX := plane_mono b.flat_last (Finset.mem_image_of_mem sec s.2.2.1.property)
  have in0 := plane_mono b.flat_last (Finset.mem_image_of_mem sec s.2.2.2.property)
  have sx := on_axis (FrameSide.confined ev inX (.inl hX))
  have sz := on_axis (FrameSide.confined ev in0 (.inr h0))
  refine ⟨s,z,⟨c0,cX,c1,e.2⟩,c0,cX,?_,?_,?_,?_⟩
  · intro eq
    apply ne0
    rw [sz,eq,map_zero,zero_mul]
  · intro eq
    apply neX
    rw [sx,eq,map_one,one_mul]
  · rw [← sz]
    exact (congrArg s.1.val h0).trans c0
  rw [← sx]
  exact (congrArg s.1.val hX).trans cX

theorem cost_per_index (core : Core T) (tight : w.Tight) (v : b.ReturnWindow p j k)
    (s : Two.Index b.flatDepth) :
    mass T.wt (fun i => w.listed k s i ∧ b.sideLevel ≤ atCore T v.f i) ≤ 3*b.stepOne := by
  obtain ⟨⟨R⟩,⟨S⟩⟩ := v.both
  have lev : b.flatDepth ≤ w.laterInput := b.flat_cap.trans
    ((jump_order (by decide : 10005 ≤ 16000) _).trans w.above_fee)
  have sh (z : ↥(points b.flatDepth)) :=
    opSet_mono _ lev ((mem_points _).mp z.property).1
  exact (w.count_returns core tight k s.1 (v.ratio_short w)
    (sh s.2.2.2) (sh s.2.2.1) (WordEst.inv_pos_of (Regular.p100 b.secnd_big)) R S).trans b.total_pay

theorem last_bound (core : Core T) (tight : w.Tight) (k : Bool) :
    mass T.wt (w.lastSide k) ≤ 2*Child.loss := by
  obtain ⟨v⟩ := b.return_offer p j k core
  let F := fun s i => w.listed k s i ∧ b.sideLevel ≤ atCore T v.f i
  have h : mass T.wt (fun i => ∃ s, F s i) ≤ Child.loss := by
    refine (mass_exists_le _ T.wt_nn F).trans
      ((Finset.sum_le_sum (fun s _ => w.cost_per_index core tight v s)).trans ?_)
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact b.names_pay
  refine (mass_mono T.wt_nn ?_).trans ((mass_or T.wt_nn v.miss h).trans_eq (by ring))
  intro i e
  rcases lt_or_ge (atCore T v.f i) b.sideLevel with lo|hi
  · exact .inl ⟨w.axis e,lo⟩
  obtain ⟨s,hs⟩ := w.assign e
  exact .inr ⟨s,hs,hi⟩

end LineTest

theorem last_estimate (core : Core T) (b : Second a y) : b.LastEstimate := by
  intro p j
  obtain ⟨w,cap⟩ := b.tight_line core p j
  exact ⟨w,fun k => (w.last_bound core cap k).trans
    (mul_le_mul_of_nonneg_right (by norm_num) Child.lp.le)⟩

theorem correct_fourth (core : Core T) (b : Second a y) : b.ColorEstimate :=
  (last_estimate core b).colors core

#print axioms LineTest.assign
#print axioms LineTest.last_bound
#print axioms correct_fourth
end ConcreteF.Windows.Second
