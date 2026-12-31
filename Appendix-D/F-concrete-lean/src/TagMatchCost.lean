import TagPad

/-! Costs for comparing a parent and a child by their common side. -/
open scoped Classical
open ConcreteF.Final ConcreteF.Physical ConcreteF.TriEnergy ConcreteF.Motions
open ConcreteF.TriEnergy.Residual.FixedField (sites frameSize star_paid)
open ConcreteF.TriEnergy.Positive (Family conflict singles)
open ConcreteF.TriEnergy.Signed (atCore moveConst)
open ConcreteF.LinearChild (loss pos top)
open ExplicitCurve (E P)
noncomputable section
namespace ConcreteF.Windows.Regular
set_option maxHeartbeats 700000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

def commonBudget (b : ℕ) := jump 140 b
def inputBudget (b : ℕ) := jump 150 b
def scalarLevel (u : ℕ) := loss (jump 129 u)
variable {u b : ℕ}

theorem match_paid (big : primeP ≤ u) (le : u ≤ b) :
    frameSize (jump 127 u) ≤ commonBudget b ∧
    24*loss (inputBudget b) ≤ loss (E (commonBudget b)) ∧
    E (commonBudget b) ≤ rowCost b := by
  have hi := big.trans ((jump 127).grows _)
  have start : Residual.FixedField.starInput (jump 127 u) ≤ jump 128 b :=
    (star_paid hi).trans (Price.budget ((jump 127).mono le))
  have fr := Price.budget (Price.budget (Price.budget start))
  have v : E (commonBudget b) ≤ jump 141 b := (E_le_jump 140 _).trans (jump_twice _ _)
  have high := big.trans (le.trans (((jump 140).grows b).trans (E.grows _)))
  have fee : P (E (commonBudget b)) ≤ inputBudget b :=
    (P.mono v).trans ((P_le_jump 0 _).trans (jump_comp (by decide) (by decide)))
  have z := multiplied_inv high ((by decide : 24 ≤ 100).trans (p100 high)) fee
  norm_num only [Nat.cast_ofNat] at z
  exact ⟨fr.trans (jump_order (by decide) _),z,v.trans (jump_order (by decide) _)⟩

theorem match_level (big : primeP ≤ u) :
    directionLevel u ≤ rowLevel u ∧ directionLevel u ≤ 1 ∧
    scalarLevel u ≤ Signed.beta (directionLevel u) (loss u) ∧
    Signed.level (directionLevel u) (loss u) ≤ directionLevel u := by
  have h := big.trans ((jump 127).grows u)
  have low := WordEst.inv_mono (p100 big) ((jump 127).grows u)
  have e := Signed.level_lower (Residual.FixedField.million h) le_rfl low
  have p : (0:ℝ) < jump 127 u := Nat.cast_pos.mpr (primeP_prime.pos.trans_le h)
  have n : (jump 127 u)^6 ≤ jump 129 u :=
    (Row.Sc.pow_le_P (p100 h) (by decide)).trans ((P_le_jump 0 _).trans (jump_comp (by decide) (by decide)))
  have cut : scalarLevel u ≤ Signed.level (directionLevel u) (loss u) :=
    (inv_anti₀ (pow_pos p _) (by exact_mod_cast n)).trans e
  have lev : 0 < directionLevel u := pos h
  have sp : 0 < scalarLevel u := pos (big.trans ((jump 129).grows _))
  have c := (Signed.clipSize_bounds lev (top h) (pos big) (top big)).1
  have sm : Signed.beta (directionLevel u) (loss u) ≤ directionLevel u :=
    div_le_self lev.le (by linarith only [c])
  unfold Signed.level at cut ⊢
  exact ⟨WordEst.inv_mono (p100 (big.trans ((jump 6).grows _))) (jump_order (by decide) _),
    top h,by linarith only [cut,sp],by linarith only [sm,lev]⟩

#print axioms match_paid
end ConcreteF.Windows.Regular
