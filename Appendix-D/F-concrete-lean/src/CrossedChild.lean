import CrossedReturn

/-!
# A positive marker off the horizontal side of a wrong chart

If the two horizontal colors are absent away from their line, the
child supplies unrestricted base motions. The preceding return bound
excludes those motions on the high supporting-line rows.
-/
open scoped Classical
open RationalSections RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.BranchGeometry
open ConcreteF.SecondChart (Good Bdd gT pole)
open ConcreteF.Child
noncomputable section
namespace ConcreteF.Windows.Second.LineTest
set_option maxHeartbeats 1250000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

variable {T : Table Ground} {x y : ℕ} {a : First T x} {b : Second a y}
    {p : b.scales.Draw} {j : TripleIndex} (w : b.LineTest p j)
    {X Y Z : Pt Ground} {n : ℕ}

theorem missed_named (core : Core T)
    (h : Good X Y Z) (hx : Bdd omegaK b.copyDepth X) (hy : Bdd omegaK b.copyDepth Y)
    (hz : Bdd omegaK b.copyDepth Z)
    (sk : Crossed.skew (sideM Y Z) (vertices b.scales p j.val.2.1)
      (vertices b.scales p j.val.2.2) ≠ 0) (f : Paint) :
    mass T.wt (fun i => b.fromSide p j i ∧ w.High i ∧
      colorCase T (gT h) (baseDepth b.copyDepth) f i) ≤ loss/2 + 2*loss := by
  have big := b.highCopy
  have price := b.line_room.trans b.lateReady.room
  obtain ⟨v,unit,miss,motion⟩ := all_names core big price h hx hy hz f
  have cm := opSet_mono _ ((show b.copyDepth+3 ≤ b.copyDepth+5 by omega).trans (cheap_chart big))
    (SecondChart.pole_mem hx hy hz)
  have m : b.copyDepth+2 ≤ b.lineScale :=
    (Nat.add_le_add ((jump 102).grows _) (by decide : 2 ≤ 9)).trans b.side_above
  have ex := w.invariant_exclusion (sideC Y Z) (opSet_mono _ m (sideM_mem hy hz)) sk unit
    (fun r hr => by rw [← chart_conj h r]; exact motion _ _ cm hr)
  refine le_trans (mass_mono T.wt_nn ?_) (mass_or T.wt_nn miss ex)
  rintro i ⟨side,high,c⟩
  rcases lt_or_ge (v (row T T.core i)) baseThreshold with lo|hi
  · exact .inl ⟨c,lo⟩
  exact .inr ⟨side,hi,high⟩

theorem missed (core : Core T)
    (h : Good X Y Z) (hx : Bdd omegaK b.copyDepth X) (hy : Bdd omegaK b.copyDepth Y)
    (hz : Bdd omegaK b.copyDepth Z)
    (sk : Crossed.skew (sideM Y Z) (vertices b.scales p j.val.2.1)
      (vertices b.scales p j.val.2.2) ≠ 0) (inc : baseDepth b.copyDepth ≤ n) :
    mass T.wt (fun i => b.fromSide p j i ∧ w.High i ∧
      seen {0,1,RatFunc.X} (T.colors i ∘ gT h) ∧ ¬off (T.colors i ∘ gT h) n) ≤ 15*loss := by
  let F := fun f i => b.fromSide p j i ∧ w.High i ∧
    colorCase T (gT h) (baseDepth b.copyDepth) f i
  refine le_trans (mass_mono T.wt_nn ?_) ((mass_exists_le _ T.wt_nn F).trans ?_)
  · rintro i ⟨side,high,hit,no⟩
    obtain ⟨f,x,y,z⟩ := Child.named hit
    exact ⟨f,side,high,x,y,z,fun r hr nc => unpaint y z no _ (plane_mono inc hr) nc⟩
  refine (Finset.sum_le_sum (fun f _ => w.missed_named core h hx hy hz sk f)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have few : (Fintype.card Paint:ℝ) ≤ 6 := by exact_mod_cast Blocks.paint_card_le
  exact (mul_le_mul_of_nonneg_right few (by have := lp; positivity : 0 ≤ loss/2+2*loss)).trans_eq
    (by ring)

#print axioms missed
end ConcreteF.Windows.Second.LineTest
