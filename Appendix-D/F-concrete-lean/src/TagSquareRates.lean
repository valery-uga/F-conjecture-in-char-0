import TagSharedIndex

/-! The thresholds for the two squares precede the requested drift. -/
open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy
open ConcreteF.TriEnergy.Residual.FixedField (frameSize starRate million)
open ConcreteF.LinearChild (loss pos top dualLevel)
open ExplicitCurve (E P)
noncomputable section
namespace ConcreteF.Windows.Regular
set_option maxHeartbeats 800000
set_option maxRecDepth 4600
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

def squareSeed (u : ℕ) := jump 112 u
def squareLevel (u : ℕ) := baseLevel (squareSeed u)
def squareOut (u : ℕ) := Signed.level (squareLevel u) (loss u)
def lineLevel (u : ℕ) := loss (jump 125 u)
def meetCost (b : ℕ) := jump 125 b
def squareCost (b : ℕ) := jump 130 b
def rowCost (b : ℕ) := jump 160 b
variable {u b : ℕ}

theorem multiplied_inv {m n k : ℕ} (big : primeP ≤ m) (num : k ≤ m) (price : P m ≤ n) :
    (k:ℝ)*loss n ≤ loss m := by
  have a := primeP_prime.pos.trans_le big
  have c := a.trans_le ((P.grows _).trans price)
  rw [loss,loss,←div_eq_mul_inv,←one_div,div_le_div_iff₀ (Nat.cast_pos.mpr c) (Nat.cast_pos.mpr a),one_mul]
  have f : k*m ≤ P m := (Nat.mul_le_mul_right m num).trans
    ((sq m).symm.le.trans (Row.Sc.pow_le_P (p100 big) (by decide)))
  exact_mod_cast f.trans price

theorem square_lower (big : primeP ≤ u) :
    squareLevel u ≤ dualLevel (jump 1 u) ∧ squareLevel u ≤ rowLevel u ∧
    squareLevel u ≤ 1 ∧ loss (meetCost u) ≤ squareOut u ∧
    frameSize (stage (squareSeed u)) ≤ meetCost u := by
  have hu := big.trans ((jump 112).grows u)
  have high := hu.trans ((jump 3).grows (squareSeed u))
  have xl := (jump 3).grows (squareSeed u)
  have d : jump 111 (jump 1 u) ≤ squareSeed u := jump_comp (by decide) (by decide)
  have e : jump 6 u ≤ squareSeed u := jump_order (by decide) _
  have lo := WordEst.inv_mono (p100 big) (((jump 112).grows _).trans xl)
  have pm : P (stage (squareSeed u)) ≤ meetCost u :=
    (P_le_jump 0 _).trans (((jump 0).mono
      (jump_comp (by decide : 3 < 113) (by decide : 112 < 113))).trans (jump_comp (by decide) (by decide)))
  have l := Signed.level_lower (million high) le_rfl lo
  have pow := (Row.Sc.pow_le_P (p100 high) (by decide : 6 ≤ 125)).trans pm
  have p : (0:ℝ) < stage (squareSeed u) := Nat.cast_pos.mpr (primeP_prime.pos.trans_le high)
  have fr := (base_charge hu le_rfl (α := loss (squareSeed u)) (η := loss (squareSeed u)) le_rfl le_rfl)
  refine ⟨WordEst.inv_mono (p100 (big.trans (((jump 1).grows _).trans ((jump 111).grows _)))) (d.trans xl),
    WordEst.inv_mono (p100 (big.trans ((jump 6).grows _))) (e.trans xl),top high,
    (inv_anti₀ (pow_pos p _) (by exact_mod_cast pow)).trans l,?_⟩
  exact fr.1.trans (jump_comp (by decide) (by decide))

theorem square_pay (big : primeP ≤ u) (later : u ≤ b) :
    2*(8*loss (rowCost b)) ≤ Signed.workPrecision (squareLevel u) (loss u)
      (starRate (stage (squareSeed u))) (loss (squareCost b)) ∧
    loss (rowCost b) ≤ Signed.workError (squareLevel u) (loss u)
      (starRate (stage (squareSeed u))) (loss (squareCost b)) ∧
    2*loss (squareCost b) ≤ loss (E (meetCost b)) := by
  have hi := big.trans later
  have l : squareSeed u ≤ squareCost b := jump_le (by decide) later
  have a := base_charge (big.trans ((jump 112).grows _)) l
    (WordEst.inv_mono (p100 big) ((jump 112).grows _)) le_rfl
  have f : primeP ≤ baseFee (squareCost b) := (hi.trans ((jump 130).grows b)).trans ((jump 20).grows (squareCost b))
  have cost : P (baseFee (squareCost b)) ≤ rowCost b :=
    (P_le_jump 0 _).trans (((jump 0).mono
      (jump_comp (by decide : 20 < 131) (by decide : 130 < 131))).trans (jump_comp (by decide) (by decide)))
  have low := p100 f
  have z := multiplied_inv f ((by decide : 16 ≤ 100).trans low) cost
  have h := hi.trans (((jump 125).grows _).trans (E.grows _))
  have v : P (E (meetCost b)) ≤ squareCost b :=
    (P_le_jump 0 _).trans (((jump 0).mono
      (Price.budget (show meetCost b ≤ jump 125 b from le_rfl))).trans (jump_comp (by decide) (by decide)))
  have two := multiplied_inv h (primeP_prime.two_le.trans h) v
  norm_num only [Nat.cast_ofNat] at z two
  exact ⟨(by linarith only [z] : 2*(8*loss (rowCost b)) ≤ loss (baseFee (squareCost b))).trans a.2.1,
    (WordEst.inv_mono low ((P.grows _).trans cost)).trans a.2.2,two⟩

#print axioms square_pay
end ConcreteF.Windows.Regular
