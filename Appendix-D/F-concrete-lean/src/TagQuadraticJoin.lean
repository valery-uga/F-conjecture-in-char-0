import TagQuadratic

/-! Combining a pair of motions in a parent and a child. -/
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
variable {T : Table Ground} {m : Posn Ground} {p u r j : ℕ} {η : ℝ}
  {f g : T.Point → ℝ} {h l : RatFunc Ground}

def pairLevel (u : ℕ) := loss (jump 110 u)
def dualLevel (u : ℕ) := loss (jump 111 u)

theorem add_pair (big : primeP ≤ u) (later : jump 110 u ≤ r)
    (step : JointWindow.steps (loss u) (pairLevel u) η ≤ r)
    (ep : 0 < η) (one : η ≤ 1) (hf : UnitVector T f) (hg : UnitVector T g)
    (df : Across T f (Row.motion h) (sites r) (loss r) (jump (j+10) r)
      (4*JointWindow.step (loss u) (pairLevel u) η))
    (dg : Across T g (Row.motion l) (sites r) (loss r) (jump (j+10) r)
      (4*JointWindow.step (loss u) (pairLevel u) η))
    (cf : mass T.wt (fun i => Cert (plane p) (T.colors i) ∧
        f (row T T.core i) < pairLevel u) ≤ loss u)
    (cg : mass T.wt (fun i => Cert (plane p) (T.colors i ∘ m) ∧
        g (row T T.core i) < pairLevel u) ≤ loss u) :
    ∃ v : T.Point → ℝ, UnitVector T v ∧
      Across T v (Row.motion (h+l)) (sites (E (E r))) (loss (E (E r))) (jump j (E (E r))) (2*η) ∧
      mass T.wt (fun i => shared T p m i ∧ v (row T T.core i) < dualLevel u) ≤ 3*loss u := by
  have high := big.trans ((jump 110).grows u)
  have hr := high.trans later
  have ok : Valid (loss u) (pairLevel u) η := ⟨pos big,top big,pos high,top high,ep,one⟩
  have cost : H 5 (jump j) r ≤ jump (j+10) r :=
    (ExplicitCurve.levels_mono (by decide : 5 ≤ 6) _ _).trans
      ((Regular.later _ _).trans (jump_order (by omega) _))
  have fit := (Nat.le_succ _).trans ((affordable (jump j) hr step).trans cost)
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

#print axioms add_pair
end ConcreteF.LinearChild
