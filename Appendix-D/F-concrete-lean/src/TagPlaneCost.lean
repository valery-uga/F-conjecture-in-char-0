import TailScalar
import TagMany

/-! Costs of transporting target scalars back to an arbitrary regular parent. -/
open scoped Classical
open ConcreteF.Final ConcreteF.Physical ConcreteF.Motions ConcreteF.TriEnergy
open ConcreteF.TriEnergy.Residual.FixedField (sites starRate frameSize million)
open ConcreteF.LinearChild (loss top pos)
open ExplicitCurve (H E P Size)
noncomputable section
namespace ConcreteF.Windows.Regular
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

def planeSeed (u : ℕ) := jump 130 u
def planeLevel (u : ℕ) := baseLevel (planeSeed u)
def planeOut (u : ℕ) := loss (jump 135 u)
def planeCost (b : ℕ) := jump 155 b
variable {u b : ℕ} {η : ℝ}

theorem plane_values (big : primeP ≤ u) :
    planeLevel u ≤ scalarLevel u ∧ planeLevel u ≤ loss (jump 110 u) ∧
    planeLevel u ≤ 1 ∧ planeOut u ≤ Signed.level (planeLevel u) (loss u) := by
  have high : primeP ≤ stage (planeSeed u) :=
    big.trans (((jump 130).grows _).trans ((jump 3).grows _))
  have l : jump 129 u ≤ stage (planeSeed u) :=
    (jump_order (by decide : 129 ≤ 130) _).trans ((jump 3).grows _)
  have v := (jump_order (by decide : 110 ≤ 129) _).trans l
  have p : (0:ℝ) < stage (planeSeed u) := Nat.cast_pos.mpr (primeP_prime.pos.trans_le high)
  have c : P (stage (planeSeed u)) ≤ jump 135 u :=
    (P_le_jump 0 _).trans (((jump 0).mono
      (jump_comp (by decide : 3 < 131) (by decide : 130 < 131))).trans (jump_comp (by decide) (by decide)))
  have price := (Row.Sc.pow_le_P (p100 high) (by decide : 6 ≤ 125)).trans c
  refine ⟨WordEst.inv_mono (p100 (big.trans ((jump 129).grows _))) l,
    WordEst.inv_mono (p100 (big.trans ((jump 110).grows _))) v,top high,?_⟩
  have d := WordEst.inv_mono (p100 big) (((jump 129).grows _).trans l)
  exact (inv_anti₀ (pow_pos p _) (by exact_mod_cast price)).trans
    (Signed.level_lower (million high) le_rfl d)

theorem plane_payment (big : primeP ≤ u) (le : u ≤ b) (he : loss b ≤ η) :
    frameSize (stage (planeSeed u)) ≤ planeCost b ∧
    2*loss (planeCost b) ≤ Signed.workPrecision (planeLevel u) (loss u)
      (starRate (stage (planeSeed u))) η ∧
    loss (planeCost b) ≤ Signed.workError (planeLevel u) (loss u)
      (starRate (stage (planeSeed u))) η := by
  have hi : primeP ≤ planeSeed u := big.trans ((jump 130).grows _)
  have up : planeSeed u ≤ planeSeed b := (jump 130).mono le
  have fee := (WordEst.inv_mono (p100 (big.trans le)) ((jump 130).grows b)).trans he
  obtain ⟨fr,prec,rate⟩ := base_charge hi up
    (WordEst.inv_mono (p100 big) ((jump 130).grows _)) fee
  have v : P (baseFee (planeSeed b)) ≤ planeCost b :=
    (P_le_jump 0 _).trans (((jump 0).mono
      (jump_comp (by decide : 20 < 131) (by decide : 130 < 131))).trans (jump_comp (by decide) (by decide)))
  have hv : primeP ≤ baseFee (planeSeed b) := hi.trans (up.trans ((jump 20).grows _))
  have two := multiplied_inv hv (primeP_prime.two_le.trans hv) v
  rw [Nat.cast_ofNat] at two
  exact ⟨fr.trans ((P.grows _).trans v),two.trans prec,
    (WordEst.inv_mono (p100 hv) ((P.grows _).trans v)).trans rate⟩

#print axioms plane_payment
end ConcreteF.Windows.Regular
