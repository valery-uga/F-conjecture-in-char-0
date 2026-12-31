import PoleContract

open scoped Classical
open RationalSections RationalSections.LabelHeight RationalSections.Compactness
open ExplicitCurve (H E P count)
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.BranchGeometry
open ConcreteF.SecondChart (sec Bdd)
open ConcreteF.TriEnergy.Residual.FixedField (sites)
noncomputable section
namespace ConcreteF.Windows
set_option maxHeartbeats 1350000
set_option maxRecDepth 5000
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

namespace PoleBudget
def pay (c : ℕ) := jump 500 c
def precision (c : ℕ) := ((jump 206 c : ℕ):ℝ)⁻¹
def drift (c : ℕ) := ((pay c:ℕ):ℝ)⁻¹
def level (c : ℕ) := ((jump 208 c:ℕ):ℝ)⁻¹

variable {D c : ℕ}

theorem card_low (big : primeP ≤ D) (cap : D ≤ jump 203 c) :
    Fintype.card (Two.Index D) ≤ jump 205 c := by
  have h := Regular.p100 big
  have k := (Nat.le_mul_of_pos_right (Fintype.card (Two.Index D))
    (by omega : 0 < D)).trans (Two.count h)
  have b : P D ≤ jump 204 c :=
    ((P.mono cap).trans (P_le_jump 203 _)).trans (jump_twice 203 _)
  exact k.trans (((P.mono b).trans (P_le_jump 204 _)).trans (jump_twice 204 _))

theorem low_level (big : primeP ≤ D) (cap : D ≤ jump 203 c) :
    level c ≤ Confine.finalLevel (precision c) / Fintype.card (Two.Index D) := by
  let t := jump 206 c
  have h : primeP ≤ t := big.trans (cap.trans (jump_order (by decide) _))
  have l := Regular.p100 h
  have unit : precision c ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast primeP_prime.pos.trans_le h)
  have p := (Confine.rates h (le_refl (precision c)) unit
    (le_refl (precision c)) unit).2.2
  have u : E t ≤ jump 207 c := (E_le_jump 206 _).trans (jump_twice _ _)
  let m := Fintype.card (Two.Index D)
  have many : m ≤ jump 207 c := (card_low big cap).trans (jump_order (by decide) _)
  have k : 100 ≤ jump 207 c := l.trans ((E.grows _).trans u)
  have size : E t*m ≤ jump 208 c :=
    (Nat.mul_le_mul u many).trans ((show jump 207 c * jump 207 c ≤ P (jump 207 c)
      by rw [← sq]; exact Row.Sc.pow_le_P k (by decide)).trans
      ((P_le_jump 207 _).trans (jump_twice _ _)))
  let _ := Support.populated D
  have pos : 0 < E t*m := Nat.mul_pos (primeP_prime.pos.trans_le (h.trans (E.grows _))) Fintype.card_pos
  refine (inv_anti₀ (Nat.cast_pos.mpr pos) (Nat.cast_le.mpr size)).trans ?_
  rw [Nat.cast_mul,mul_inv,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right p (by positivity)

end PoleBudget
end ConcreteF.Windows
