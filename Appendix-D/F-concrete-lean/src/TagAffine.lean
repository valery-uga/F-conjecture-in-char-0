import TagTwoTranslations

/-! Localized affine translations on the whole regular event. -/
open scoped Classical
open RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.Physical ConcreteF.TriEnergy ConcreteF.Motions
open ConcreteF.TriEnergy.Residual.FixedField (sites sites_mono)
open ConcreteF.LinearChild (loss pos top)
open ConcreteF.TriEnergy.Signed (atCore)
open ExplicitCurve (H E P Size)
open RatFunc (C X)
noncomputable section
namespace ConcreteF.Windows.Regular
set_option maxHeartbeats 1000000
set_option maxRecDepth 4600
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {T : Table Ground} {h : RatFunc Ground} {p x b j r d : ℕ} {η : ℝ}

def highLevel (x : ℕ) := loss (jump 200 x)
theorem advance_twice (x : ℕ) : advance (advance x) ≤ jump 107 x :=
  (step_price _).trans (((jump 106).mono (step_price x)).trans (jump_twice _ _))

theorem threshold_paid (big : primeP ≤ x) : highLevel x ≤ dualThreshold x := by
  have a := ((jump 140).mono (advance_twice x)).trans
    (jump_comp (by decide : 140 < 141) (by decide : 107 < 141))
  have b := ((jump 135).mono a).trans
    (jump_comp (by decide : 135 < 142) (by decide : 141 < 142))
  have l := (Nat.le_add_right _ _).trans (step_le big)
  have m := (Nat.le_add_right _ _).trans (step_le (big.trans l))
  have low : x ≤ P (doubleAfter (advance x)) :=
    l.trans (m.trans (((jump 140).grows _).trans (((jump 135).grows _).trans
      ((P.grows _).trans (P.grows _)))))
  have v : P (doubleAfter (advance x)) ≤ jump 200 x :=
    (P_le_jump 0 _).trans (((jump 0).mono ((P_le_jump 0 _).trans
      (((jump 0).mono b).trans (jump_comp (by decide : 0 < 143) (by decide : 142 < 143))))).trans
        (jump_comp (by decide) (by decide)))
  exact WordEst.inv_mono (p100 (big.trans low)) v

structure Affine (T : Table Ground) (p x r n : ℕ) (η : ℝ) where
  f : ↥(sites r) → T.Point → ℝ
  const : placed T 1 r n r η f
  linear : placed T X r n r η f
  cover : mass T.wt (emptyAt T (fun i => Cert (plane p) (T.colors i)) f (highLevel x)) ≤ loss x

theorem affine (core : Envelope T) (j : ℕ) (big : primeP ≤ p) (le : p ≤ x)
    (early : jump 107 x ≤ b) (he : loss b ≤ η)
    (room : jump (j+1110) b ≤ actionDepth) :
    ∃ r, b ≤ r ∧ jump j r ≤ jump (j+1110) b ∧ Nonempty (Affine T p x r (jump j r) η) := by
  have cost : H 1107 (jump j) b ≤ jump (j+1110) b :=
    ((H 1107).mono (jump_order (Nat.le_add_right j 1107)) b).trans
      ((Support.higher (by omega : 1107 ≤ j+1107) _).trans (jump_order (by omega) _))
  have paid := ((jump (j+1110)).grows b).trans room
  have lin : isSection (X : RatFunc Ground) := ⟨1,0,by simp [lin]⟩
  obtain ⟨s,bs,ks,f,fx,fc,cover⟩ := two_translations core big le ((advance_twice x).trans early)
    paid lin (opSet_X _ _) he (jump j) b le_rfl (cost.trans room)
  exact ⟨s,bs,ks.trans cost,⟨f,fc,fx,(mass_mono T.wt_nn (fun _ i =>
    ⟨i.1,fun ⟨v,hv⟩ => i.2 ⟨v,(threshold_paid (big.trans le)).trans hv⟩⟩)).trans cover⟩⟩

#print axioms affine
end ConcreteF.Windows.Regular
