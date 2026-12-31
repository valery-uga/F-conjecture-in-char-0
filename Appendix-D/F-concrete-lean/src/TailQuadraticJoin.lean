import TailFrameLinear

/-! Continuation version of TagQuadraticJoin. Only the depth of subsequent requests depends on the tail. -/
open scoped Classical
open ExplicitCurve (E H P Size)
open RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy ConcreteF.Physical
open ConcreteF.Windows
open ConcreteF.JointWindow (UnitVector Across Valid)
open ConcreteF.TriEnergy.Residual.FixedField (sites sites_mono)
noncomputable section
namespace ConcreteF.LinearChild
set_option maxHeartbeats 1200000
set_option maxRecDepth 4300
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
open ConcreteF.Windows
variable (K : ExplicitCurve.Size)
variable {T : Table Ground} {m : Posn Ground} {p u r j : ℕ} {η : ℝ}

theorem add_pair_tail (big : primeP ≤ u) (later : jump 110 u ≤ r)
    (step : JointWindow.steps (loss u) (pairLevel u) η ≤ r)
    (ep : 0 < η) (one : η ≤ 1) (hf : UnitVector T f) (hg : UnitVector T g)
    (df : Across T f (Row.motion h) (sites r) (loss r) (rise K (j+10) r)
      (4*JointWindow.step (loss u) (pairLevel u) η))
    (dg : Across T g (Row.motion l) (sites r) (loss r) (rise K (j+10) r)
      (4*JointWindow.step (loss u) (pairLevel u) η))
    (cf : mass T.wt (fun i => Cert (plane p) (T.colors i) ∧
        f (row T T.core i) < pairLevel u) ≤ loss u)
    (cg : mass T.wt (fun i => Cert (plane p) (T.colors i ∘ m) ∧
        g (row T T.core i) < pairLevel u) ≤ loss u) :
    ∃ v : T.Point → ℝ, UnitVector T v ∧
      Across T v (Row.motion (h+l)) (sites (E (E r))) (loss (E (E r))) (rise K j (E (E r))) (2*η) ∧
      mass T.wt (fun i => shared T p m i ∧ v (row T T.core i) < dualLevel u) ≤ 3*loss u := by
  have high := big.trans ((jump 110).grows u)
  have hr := high.trans later
  have ok : Valid (loss u) (pairLevel u) η := ⟨pos big,top big,pos high,top high,ep,one⟩
  have cost : H 5 (rise K j) r ≤ rise K (j+10) r :=
    (ExplicitCurve.levels_mono (by decide : 5 ≤ 6) _ _).trans
      ((rise_later K _ _).trans (rise_order K (by omega) _))
  have fit := (Nat.le_succ _).trans ((affordable (rise K j) hr step).trans cost)
  have ne := WordEst.inv_mono (Regular.p100 hr) (E.grows r)
  obtain ⟨v,unit,miss,move⟩ := JointWindow.sum_directions ok
    (pos (hr.trans (E.grows _))) hf hg
    (df.weaken (Finset.Subset.refl _) ne fit le_rfl)
    (dg.weaken (Finset.Subset.refl _) ne fit le_rfl)
  have lv : dualLevel u ≤ JointWindow.level (loss u) (pairLevel u) :=
    (WordEst.inv_mono (Regular.p100 (high.trans (E.grows _)))
      ((E_le_jump 110 _).trans (jump_twice _ _))).trans
      (ObliqueMixed.level_paid high ok (WordEst.inv_mono (Regular.p100 big) ((jump 110).grows _)) le_rfl)
  refine ⟨v,unit,move.weaken (sites_mono ((E.grows _).trans (E.grows _)))
    (narrow hr step) le_rfl le_rfl,?_⟩
  refine (mass_mono T.wt_nn ?_).trans ((mass_or T.wt_nn cf
    (mass_or T.wt_nn cg miss.le)).trans_eq (by ring))
  rintro i ⟨⟨c1,c2⟩,lo⟩
  rcases lt_or_ge (f (row T T.core i)) (pairLevel u) with no|yes
  · exact .inl ⟨c1,no⟩
  rcases lt_or_ge (g (row T T.core i)) (pairLevel u) with no|yes'
  · exact .inr (.inl ⟨c2,no⟩)
  exact .inr (.inr ⟨yes',yes,lo.trans_le lv⟩)


#print axioms add_pair_tail
end ConcreteF.LinearChild
