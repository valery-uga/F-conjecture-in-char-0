import GroupMany

/-! The full quadratic family may be tested after a finite continuation. -/
open scoped Classical
open ConcreteF.Final ConcreteF.Physical ConcreteF.TriEnergy ConcreteF.Motions
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.TriEnergy.Positive (Family)
open ConcreteF.LinearChild (loss pos top)
open ConcreteF.SecondChart (Good Bdd gT)
open ExplicitCurve (H E P Size count)
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 1250000
set_option maxRecDepth 4700
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
open Regular (p100 bothAt emptyAt pad_cover)
variable {T : Table Ground} {p u b n d s r j : ℕ} {x : ℕ} {τ δ η : ℝ}
  {B : T.Active → Prop}
open ConcreteF.LinearChild (Menu active short count_at)
open Regular (advance stage step_le menu_count menu_level)

def horCost (x : ℕ) := advance2 (jump 210 (advance x))

theorem hor_price (big : primeP ≤ p) (le : p ≤ x) :
    (Fintype.card (Menu p):ℝ)*(176*loss (Regular.stage x)) ≤ loss x := by
  let u := jump 1 x
  have xu := (jump 1).grows x
  have high : primeP ≤ u := big.trans (le.trans xu)
  have a : 100 ≤ u := p100 high
  have h : 176 ≤ u := (by decide : 176 ≤ 10^9).trans (Regular.huge high)
  have cost : Fintype.card (Menu p)*176*x ≤ Regular.stage x := by
    refine (Nat.mul_le_mul (Nat.mul_le_mul (count_at big le) h) xu).trans ?_
    rw [←sq,←pow_succ]
    exact (Row.Sc.pow_le_P a (by decide)).trans
      ((P_le_jump 0 _).trans (jump_comp (by decide) (by decide)))
  have good := primeP_prime.pos.trans_le (big.trans le)
  have hp : (0:ℝ) < x := Nat.cast_pos.mpr good
  have hq : (0:ℝ) < Regular.stage x := Nat.cast_pos.mpr (good.trans_le ((jump 3).grows x))
  rw [loss,loss,←mul_assoc,←div_eq_mul_inv,←one_div,div_le_div_iff₀ hq hp,one_mul]
  exact_mod_cast cost

theorem hor_branch (core : Envelope T) (big : primeP ≤ p) (le : p ≤ x)
    (later : jump 1010 (advance x) ≤ b) (paid : b ≤ actionDepth)
    (fee : 4*loss b ≤ η) (k : Menu p) :
    FullDelayed T (fun i => childAt T p i ∧ active T k i) 1261 b
      (loss (horCost x)) (176*loss (Regular.stage x)) η := by
  have hi := big.trans le
  have low := (step_le hi)
  have up := (Nat.le_add_right _ 9).trans low
  have hp := hi.trans up
  have high : primeP ≤ Regular.stage x := hi.trans ((jump 3).grows _)
  have fb := ((jump 1010).grows _).trans later
  have exc := LinearChild.branch core.charts.core high (le.trans ((jump 3).grows _))
    (jump_order (by decide : 104 ≤ 105) (Regular.stage x)) (fb.trans paid) k
  by_cases g : LinearChild.good k
  · have d := full_delay core hp le_rfl later (by omega : p+7 ≤ advance x) g
      (short k.1 le_rfl) (short k.2.1 le_rfl) (short k.2.2 le_rfl) fee
    have slow : loss (advance x) ≤ loss (Regular.stage x) := WordEst.inv_mono (p100 high) ((jump 105).grows _)
    refine (d.enlarge (B:=fun i => childAt T p i ∧ active T k i)
      ((mass_mono T.wt_nn ?_).trans exc)).relax le_rfl (by linarith only [slow])
    rintro i ⟨⟨child,on⟩,no⟩
    refine ⟨on,fun s => no ?_⟩
    rw [LinearChild.selected k g] at s
    exact ⟨⟨child.1,s.1⟩,on.2.normalized,s.2⟩
  exact full_void (fun _ h => g h.2.2.1) (mul_nonneg (by norm_num) (pos high).le)

theorem horizontal_group (core : Envelope T) (big : primeP ≤ p) (le : p ≤ x)
    (later : jump 1010 (advance x) ≤ b) (paid : b ≤ actionDepth)
    (fee : 4*loss b ≤ η) :
    FullDelayed T (childAt T p) 1262 b (loss (P (horCost x))) (loss x) η := by
  let _ := LinearChild.populated p
  have low := step_le (big.trans le)
  have up := ((jump 1010).grows _).trans later
  have xb := (Nat.le_add_right _ 9).trans (low.trans up)
  have v : jump 1 x ≤ horCost x := (jump_order (by decide : 1 ≤ 3) x).trans
    (((jump 105).grows _).trans (((jump 210).grows _).trans ((E.grows _).trans (E.grows _))))
  refine (full_collect (B:=childAt T p) (hor_branch core big le later paid fee)
    (big.trans (le.trans xb)) (menu_count big le up) ?_).relax
      (menu_level big le v) (hor_price big le)
  intro i pos child
  obtain ⟨k,on⟩ := LinearChild.choose core.charts.core
    ((Nat.add_le_add_right le 9).trans (low.trans (up.trans paid))) i pos child.2
  exact ⟨k,child,on⟩

#print axioms horizontal_group
end ConcreteF.Windows.Observe
