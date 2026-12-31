import LinearOffer

/-!
# Uniform degree-one translation witnesses at explicit levels

Fix the parent list and the allowed loss before requesting the drift
and the continuation. The same threshold works for all bounded
linear directions, without a simultaneous union over the directions.
-/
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

variable {T : Table Ground} {p x b : ℕ} {α η : ℝ} {h : RatFunc Ground}

theorem count_at (big : primeP ≤ p) (le : p ≤ x) :
    Fintype.card (Menu p) ≤ jump 1 x :=
  (number (Regular.p100 big)).trans ((Two.first_level p).trans ((jump 1).mono le))

theorem error_at (big : primeP ≤ p) (le : p ≤ x) :
    (Fintype.card (Menu p):ℝ)*(35*loss (jump 3 x)) ≤ loss x := by
  let u := jump 1 x
  have xu := (jump 1).grows x
  have a : 100 ≤ u := (Regular.p100 big).trans (le.trans xu)
  have h : 35 ≤ u := by omega
  have cost : Fintype.card (Menu p)*35*x ≤ jump 3 x := by
    refine (Nat.mul_le_mul (Nat.mul_le_mul (count_at big le) h) xu).trans ?_
    rw [←sq,←pow_succ]
    exact (Row.Sc.pow_le_P a (by decide)).trans
      ((P_le_jump 0 _).trans (jump_comp (by decide) (by decide)))
  have pos := primeP_prime.pos.trans_le (big.trans le)
  have hp : (0:ℝ) < x := Nat.cast_pos.mpr pos
  have hq : (0:ℝ) < jump 3 x := Nat.cast_pos.mpr (pos.trans_le ((jump 3).grows x))
  rw [loss,loss,←mul_assoc,← div_eq_mul_inv,←one_div,div_le_div_iff₀ hq hp,one_mul]
  exact_mod_cast cost

theorem level_at (big : primeP ≤ p) (le : p ≤ x) :
    loss (jump 110 x) ≤ level p (jump 105 x) := by
  let u := jump 105 x
  let _ := populated p
  have high := big.trans (le.trans ((jump 105).grows x))
  have e := high.trans (E.grows _)
  have v := valid high zero_lt_one le_rfl
  have l : (E (E u):ℝ)⁻¹ ≤ joinLevel u := ObliqueMixed.level_paid e v
    (WordEst.inv_mono (Regular.p100 high) (E.grows _)) le_rfl
  have sz : Fintype.card (Menu p) ≤ u := (count_at big le).trans (jump_order (by decide) _)
  have own := (E.grows u).trans (E.grows _)
  have cost : E (E u)*Fintype.card (Menu p) ≤ jump 110 x := by
    have a : E (E u) ≤ jump 107 x :=
      Price.budget ((E_le_jump 105 _).trans (jump_twice 105 _))
    refine (Nat.mul_le_mul a ((sz.trans own).trans a)).trans ?_
    rw [←sq]
    exact (Row.Sc.pow_le_P ((Regular.p100 e).trans ((E.grows _).trans a)) (by decide)).trans
      ((P_le_jump 0 _).trans (jump_comp (by decide) (by decide)))
  have pos : 0 < E (E u)*Fintype.card (Menu p) :=
    Nat.mul_pos (primeP_prime.pos.trans_le (e.trans (E.grows _))) Fintype.card_pos
  refine (inv_anti₀ (Nat.cast_pos.mpr pos) (Nat.cast_le.mpr cost)).trans ?_
  rw [Nat.cast_mul,mul_inv,level,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right l (by positivity)

theorem total (j b : ℕ) :
    H 9 (H 5 (jump j)) (E (jump 107 b)) ≤ jump (j+120) b := by
  let k := H 9 (jump j)
  have m : H 9 (H 5 (jump j)) ≤ H 9 k :=
    (H 9).mono (ExplicitCurve.levels_mono (by decide) _)
  have e : E (jump 107 b) ≤ jump 108 b := Price.budget le_rfl
  have fit (x) : H 10 (jump j) x ≤ jump (j+11) x :=
    ((H 10).mono (jump_order (Nat.le_add_right j 10)) x).trans
      (Support.higher (by omega : 10 ≤ j+10) x)
  have twice (x) : H 9 (H 9 (jump j)) x ≤ H 10 (jump j) x :=
    ExplicitCurve.repeat_level (H 9) (ExplicitCurve.srefl (jump j))
      (ExplicitCurve.two_le_count x) x
  have bound : H 9 (H 5 (jump j)) (E (jump 107 b)) ≤ jump (j+11) (E (jump 107 b)) :=
    (m _).trans ((twice _).trans (fit _))
  exact bound.trans (((jump (j+11)).mono e).trans
    (jump_comp (by omega : j+11 < j+120) (by omega : 108 < j+120)))

theorem translation (core : Core T) (j : ℕ) (big : primeP ≤ p)
    (le : p ≤ x) (later : x ≤ b) (la : loss x ≤ α) (el : loss b ≤ η) (one : η ≤ 1)
    (lin : isSection h) (small : h ∈ opSet omegaK x) (room : jump (j+120) b ≤ actionDepth) :
    ∃ s, b ≤ s ∧ jump j s ≤ jump (j+120) b ∧ ∃ f : T.Point → ℝ, UnitVector T f ∧
      Across T f (Row.motion h) (sites s) (s:ℝ)⁻¹ (jump j s) η ∧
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
  obtain ⟨s,lo,price,f,unit,move,miss⟩ := all core (jump j)
    (high.trans ((jump 3).grows _)) early
    (jump_comp (by decide : 104 < 105) (by decide : 3 < 105)) ep e (by linarith)
    lin (opSet_mono _ ((jump 105).grows _) small) many ((total j b).trans room)
  rw [show 2*(η/2) = η by ring] at move
  refine ⟨s,((jump 107).grows b).trans lo,price.trans (total _ _),f,unit,move,?_⟩
  exact (mass_mono T.wt_nn (fun _ i => ⟨i.1,i.2.trans_le (level_at big le)⟩)).trans
    (miss.trans ((error_at big le).trans la))

#print axioms translation
end ConcreteF.LinearChild
