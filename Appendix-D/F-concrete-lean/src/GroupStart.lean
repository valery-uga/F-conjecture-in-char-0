import GroupFuse

/-! Continuation version of TagMatchData. Only the depth of subsequent requests depends on the tail. -/
open scoped Classical
open RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.Physical ConcreteF.TriEnergy ConcreteF.Motions
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.TriEnergy.Positive (Family conflict singles)
open ConcreteF.TriEnergy.Signed (atCore moveConst)
open ConcreteF.LinearChild (loss pos top)
open ConcreteF.SecondChart (Bdd Good sec)
open ConcreteF.TwoCenter (dilation)
open ExplicitCurve (E P)
noncomputable section
namespace ConcreteF.Windows.Regular
set_option maxHeartbeats 1200000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
open ConcreteF.Windows
variable (K : ExplicitCurve.Size)
variable {T : Table Ground} {p u b r j : ℕ} {η : ℝ}
    {B : T.Active → Prop} {x y z : Pt Ground}
open ConcreteF.Windows.Observe
open RatFunc (X C)
variable {w n s : ℕ}

theorem start_affine (core : Envelope T) (big : primeP ≤ p) (le : p ≤ u)
    (later : jump 1010 u ≤ b) (room : rise K (j+1260) b ≤ actionDepth) :
    ∃ s, jump 5 b ≤ s ∧ rise K (j+1250) s ≤ rise K (j+1260) b ∧
      Nonempty (Affine T p u s (rise K (j+1250) s) (loss (jump 5 b))) := by
  have cap : ExplicitCurve.H 1107 (rise K (j+1250)) (jump 5 b) ≤ rise K (j+1260) b :=
    (rise_next K (by omega : 1107 ≤ j+1250) _).trans (rise_after K (by omega) (by omega))
  have early := (advance_twice u).trans ((jump_order (by decide : 107 ≤ 1010) _).trans
    (later.trans ((jump 5).grows b)))
  have paid := ((rise K (j+1250)).grows _).trans
    ((ExplicitCurve.pays_call (ExplicitCurve.H 1107) _ _).trans (cap.trans room))
  have lin : isSection (X : RatFunc Ground) := ⟨1,0,by simp [RationalSections.LabelHeight.lin]⟩
  obtain ⟨s,bs,ks,f,fx,fc,cover⟩ := two_translations core big le early
    paid lin (opSet_X _ _) le_rfl (rise K (j+1250)) _ le_rfl (cap.trans room)
  exact ⟨s,bs,ks.trans cap,⟨f,fc,fx,(mass_mono T.wt_nn (fun _ i =>
    ⟨i.1,fun ⟨v,hv⟩ => i.2 ⟨v,(threshold_paid (big.trans le)).trans hv⟩⟩)).trans cover⟩⟩

theorem start_row (core : Core T) (big : primeP ≤ p) (le : p ≤ u) (later : u ≤ s)
    (room : rise K (j+1250) s ≤ actionDepth) :
    ∃ f : RowLocalTail K T (j+1190) p u (rowCost s) (loss u) (loss (rowCost s)),
      rowCost s ≤ f.r ∧ rise K (j+1190) f.r ≤ rise K (j+1250) s := by
  have cap : rise K (j+1190+40) (rowCost s) ≤ rise K (j+1250) s :=
    rise_after K (by omega) (by omega)
  obtain ⟨a⟩ := row_local_tail K (j+1190) core big le (later.trans ((jump 160).grows _))
    le_rfl (top (big.trans le)) le_rfl (cap.trans room)
  exact ⟨a,((jump 20).grows _).trans a.start,(rise_order K (Nat.le_add_right _ 8) _).trans
    (a.cap.trans cap)⟩

#print axioms start_affine
end ConcreteF.Windows.Regular
