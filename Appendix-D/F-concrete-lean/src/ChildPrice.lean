import ChildSidePrep
import ChildMarkers
import ChildMotionChart

/-!
# Prices of the two changes of center in the regular second plane

We use the same loss 2^(-50) for every subsidiary operation. The first
threshold is fixed before the chart window, at the reciprocal of E u.
No bound depends on the identities of the later colors.
-/
open scoped Classical
open ExplicitCurve (P E H)
open ConcreteF.Windows ConcreteF.Windows.Regular
open ConcreteF.Final ConcreteF.CRT ConcreteF.TriEnergy
open ConcreteF.TriEnergy.Residual.FixedField (driftRate)
open ConcreteF.ChildSide (needed length tau beta eta)
noncomputable section
namespace ConcreteF.Child

set_option maxHeartbeats 1300000
set_option maxRecDepth 5000
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

def loss : ℝ := 1/2^50
def initial (u : ℕ) := (E u:ℝ)⁻¹

variable {u t n i j p : ℕ} {δ b : ℝ}

theorem lp : 0 < loss := by norm_num [loss]
theorem ltop : loss ≤ 1 := by norm_num [loss]

theorem loss_low (h : primeP ≤ u) : (u:ℝ)⁻¹ ≤ loss := by
  have a : (2:ℝ)^50 ≤ u :=
    by exact_mod_cast ((by decide +kernel : 2^50 ≤ 2^816).trans (primeP_large.le.trans h))
  exact (inv_anti₀ (by norm_num) a).trans_eq (by rw [loss,one_div])

theorem reps_cost (high : primeP ≤ t) (a : Rate t i δ) (h : Rate t j b) :
    Within t (i+(j+1)+1+1) (reps δ b) := by
  have c := p100 high
  have q := ((a.multiply (h.pow (by omega : 2 ≤ t))).by_num 16
    (by norm_num : (16:ℝ) = ((16:ℕ):ℝ)) (by decide) (by omega)).ceil
  rw [inv_div] at q
  exact q

theorem beta_cost (high : primeP ≤ t) (a : Rate t 0 δ) (h : Rate t 0 b) :
    Rate t 6 (beta δ b) := by
  have c := reps_cost high a h
  have pow := c.pow (Within.start c.base c.base)
  have q := (Within.start c.base c.base).mul pow
  have g := a.divide q (Nat.mul_pos (by decide) (pow_pos (reps_pos a.pos h.pos) _))
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] at g
  exact g

theorem tau_cost (high : primeP ≤ t) (a : Rate t 0 δ) :
    Rate t 3 (tau δ) := by
  have c := huge high
  have q := (a.pow (by omega : 3 ≤ t)).by_num (n:=2^16) (2^16)
    (by norm_num) (by decide) (by omega)
  exact q.by_num (n:=4) 4 (by norm_num) (by decide) (by omega)

theorem prices (high : primeP ≤ t) (a : Rate t 0 δ) (top : δ ≤ 1) (h : Rate t 0 b) :
    reps δ b ≤ E t ∧ ChildSide.count δ b ≤ E t ∧ length δ b ≤ E t ∧
      (driftRate δ (needed δ b))⁻¹ ≤ (E t:ℝ) := by
  have c := huge high
  have bc := beta_cost high a h
  have tc := tau_cost high a
  have v := (ChildSide.params a.pos top h.pos).1
  have lc := level_cost high bc tc v
  have rc := reps_cost high bc lc
  have er := (bc.multiply lc).by_num (n:=4) 4 (by norm_num) (by decide) (by omega)
  have rt := rate_cost high bc tc er v
  have first := (a.pow (by omega : 3 ≤ t)).by_num (n:=2^16) (2^16)
    (by norm_num) (by decide) (by omega)
  have b1 := first.by_num (n:=1024) 1024 (by norm_num) (by decide) (by omega)
  have b2 := rt.by_num (n:=4) 4 (by norm_num) (by decide) (by omega)
  have one := Within.start (by omega : 2 ≤ t) (by omega : 1 ≤ t)
  exact ⟨(reps_cost high a h).pay (by omega),rc.pay (by apply Nat.le_trans _ c; decide),
    (rt.ceil.add one).pay (by apply Nat.le_trans _ c; decide),
    (b1.minimum b2).pay (by apply Nat.le_trans _ c; decide)⟩

theorem exact_prices (big : primeP ≤ u) :
    reps loss (initial u) ≤ E (E u) ∧ ChildSide.count loss (initial u) ≤ E (E u) ∧
    length loss (initial u) ≤ E (E u) ∧
    (driftRate loss (needed loss (initial u)))⁻¹ ≤ (E (E u):ℝ) :=
  let h := big.trans (E.grows _)
  prices h (Rate.small h (loss_low h)) ltop (Rate.small h le_rfl)

theorem parent_rate (big : primeP ≤ u) :
    (E (E u):ℝ)⁻¹ ≤ rate loss (initial u) := by
  have h := big.trans (E.grows _)
  have l := p100 h
  have a := (Rate.small h (loss_low h)).multiply (Rate.small h (le_refl _))
  exact (a.by_num (n:=4) 4 (by norm_num) (by decide) (by omega)).lower (by omega)

theorem parent_paid (big : primeP ≤ u) :
    Pencil.Paid u (E (E (E u))) loss (rate loss (initial u)) := by
  have le := (E.grows u).trans (E.grows _)
  have h := big.trans le
  have e := Rate.small h (parent_rate big)
  have j : initial u ≤ 1 := inv_le_one_of_one_le₀
    (by exact_mod_cast (primeP_prime.pos.trans_le (big.trans (E.grows _))))
  have v : rate loss (initial u) ≤ 1 := by
    unfold rate
    have nn : 0 ≤ initial u := (WordEst.inv_pos_of (p100 (big.trans (E.grows _)))).le
    linarith only [mul_le_one₀ ltop nn j]
  exact full_payment big le (loss_low h) ltop (e.grow (by decide)) v

#print axioms exact_prices
#print axioms parent_paid
end ConcreteF.Child
