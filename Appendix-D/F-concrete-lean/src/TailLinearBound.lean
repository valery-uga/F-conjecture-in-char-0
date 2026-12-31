import TagRise

/-! Continuation version of LinearBound. Only the depth of subsequent requests depends on the tail. -/
open scoped Classical
open ExplicitCurve (H E P Size)
open RationalSections.LabelHeight (isSection)
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.Windows ConcreteF.Physical
open ConcreteF.JointWindow (UnitVector Across)
open ConcreteF.TriEnergy.Residual.FixedField (sites)
noncomputable section
namespace ConcreteF.LinearChild
set_option maxHeartbeats 1200000
set_option maxRecDepth 4450
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

open ConcreteF.Windows
variable (K : ExplicitCurve.Size)
variable {T : Table Ground} {p x b : ℕ} {α η : ℝ} {h : RatFunc Ground}

theorem total_tail (j b : ℕ) :
    H 9 (H 5 (rise K j)) (E (jump 107 b)) ≤ rise K (j+120) b := by
  let k := H 9 (rise K j)
  have m : H 9 (H 5 (rise K j)) ≤ H 9 k :=
    (H 9).mono (ExplicitCurve.levels_mono (by decide) _)
  have e : E (jump 107 b) ≤ jump 108 b := Price.budget le_rfl
  have fit (x) : H 10 (rise K j) x ≤ rise K (j+11) x :=
    ((H 10).mono (rise_order K (Nat.le_add_right j 10)) x).trans
      (rise_next K (by omega : 10 ≤ j+10) x)
  have twice (x) : H 9 (H 9 (rise K j)) x ≤ H 10 (rise K j) x :=
    ExplicitCurve.repeat_level (H 9) (ExplicitCurve.srefl (rise K j))
      (ExplicitCurve.two_le_count x) x
  have bound : H 9 (H 5 (rise K j)) (E (jump 107 b)) ≤ rise K (j+11) (E (jump 107 b)) :=
    (m _).trans ((twice _).trans (fit _))
  exact bound.trans (((rise K (j+11)).mono e).trans
    (rise_after K (by omega : j+11 < j+120) (by omega : 108 < j+120)))

theorem translation_tail (core : Core T) (j : ℕ) (big : primeP ≤ p)
    (le : p ≤ x) (later : x ≤ b) (la : loss x ≤ α) (el : loss b ≤ η) (one : η ≤ 1)
    (lin : isSection h) (small : h ∈ opSet omegaK x) (room : rise K (j+120) b ≤ actionDepth) :
    ∃ s, b ≤ s ∧ rise K j s ≤ rise K (j+120) b ∧ ∃ f : T.Point → ℝ, UnitVector T f ∧
      Across T f (Row.motion h) (sites s) (s:ℝ)⁻¹ (rise K j s) η ∧
      mass T.wt (fun i => Cert (plane p) (T.colors i) ∧
        f (row T T.core i) < loss (jump 110 x)) ≤ α := by
  have high := big.trans le
  have bign := high.trans later
  have ep : E (jump 105 x) ≤ jump 107 b :=
    ((E_le_jump 0 _).trans (jump_comp (by decide : 0 < 107) (by decide : 105 < 107))).trans
      ((jump _).mono later)
  have many : Fintype.card (Option (Menu p)) ≤ ExplicitCurve.count (E (jump 107 b)) := by
    rw [Fintype.card_option]
    exact (Nat.succ_le_succ ((count_at big le).trans
      ((jump_le (by decide : 1 ≤ 107) later).trans (E.grows _)))).trans (ExplicitCurve.count_ge _)
  have early : p+9 ≤ jump 3 x := (Nat.add_le_add_right le 9).trans
    ((SecondChart.plus_nine (Regular.p100 high)).trans (P_le_jump _ _))
  have e : loss (jump 107 b) ≤ η/2 := (WordEst.inv_mono
    ((Regular.p100 bign).trans (E.grows _)) (E_le_jump 107 _)).trans
      (Invariant.half_rate bign el)
  obtain ⟨s,lo,price,f,unit,move,miss⟩ := all core (rise K j)
    (high.trans ((jump 3).grows _)) early
    (jump_comp (by decide : 104 < 105) (by decide : 3 < 105)) ep e (by linarith)
    lin (opSet_mono _ ((jump 105).grows _) small) many ((total_tail K j b).trans room)
  rw [show 2*(η/2) = η by ring] at move
  refine ⟨s,((jump 107).grows b).trans lo,price.trans (total_tail K _ _),f,unit,move,?_⟩
  exact (mass_mono T.wt_nn (fun _ i => ⟨i.1,i.2.trans_le (level_at big le)⟩)).trans
    (miss.trans ((error_at big le).trans la))


#print axioms translation_tail
end ConcreteF.LinearChild
