import ObserveInside

/-! A uniform bound for the three interpolation coefficients at all places. -/
open scoped Classical
open ConcreteF.CRT ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy.Signed
open RationalSections RationalSections.LabelHeight
open RationalSections.Localization (AllPlaces placeNorm)
open RatFunc (C)
open ExplicitCurve (P E)
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {x : ℕ} {a b c : Ground}
variable {m d : ℕ} {A : Type} {v : AllPlaces Ground} {s : ℕ}
    {u y z : A → Ground} {linear starred : Bool}

open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.TriEnergy
variable {h : RatFunc Ground} {w : A → RatFunc Ground} {n : ℕ}
    {T : Table Ground} {f Y : T.Point → ℝ} {e δ ε M : ℝ} {g : Posn Ground}

variable {p q r : Ground} {R : ℝ}
open Prepared
variable {B : ℕ}

def nextWidth (B : ℕ) := innerWidth (E B)

theorem width_cost (big : primeP ≤ B) :
    12 * scalarBound B * B ≤ E B ∧ 2*B ≤ E B ∧ B+4 ≤ E B := by
  have hi := Regular.p100 big
  have u := Within.start (primeP_prime.two_le.trans big) (le_refl _)
  have h12 := u.weaken (show 12 ≤ B by omega)
  exact ⟨((h12.mul (scalarWithin big le_rfl)).mul u).pay (by omega),
    ((u.weaken (show 2 ≤ B by omega)).mul u).pay (by omega),
    (u.add (u.weaken (show 4 ≤ B by omega))).pay (by omega)⟩

theorem width_price (big : primeP ≤ B) :
    (E B:ℝ)⁻¹ ≤ (B:ℝ)⁻¹ ∧
    11*(E B:ℝ)⁻¹*scalarBound B ≤ (B:ℝ)⁻¹ ∧
    (E B:ℝ)⁻¹*(6*scalarBound B) ≤ (B:ℝ)⁻¹/2 := by
  have high := primeP_prime.pos.trans_le big
  have ep := high.trans_le (E.grows B)
  have h : 12*(scalarBound B:ℝ)*B ≤ E B := by exact_mod_cast (width_cost big).1
  have l : 12*(E B:ℝ)⁻¹*scalarBound B ≤ (B:ℝ)⁻¹ := by
    rw [mul_right_comm,←div_eq_mul_inv,←one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact h
  exact ⟨WordEst.inv_mono (Regular.p100 big) (E.grows B),
    by linarith only [l,show 0 ≤ (E B:ℝ)⁻¹ * scalarBound B by positivity],
    by linarith only [l]⟩

theorem depth_price (big : primeP ≤ d) (hm : m ≤ d) (hn : n ≤ d) :
    testDepth d m n ≤ E d ∧ wordCost d m n + 5 + 1 ≤ E d := by
  have hi := Regular.p100 big
  have u := Within.start (primeP_prime.two_le.trans big) (le_refl _)
  have h1 := u.weaken (show 1 ≤ d by omega)
  have h2 := u.weaken (show 2 ≤ d by omega)
  have h5 := u.weaken (show 5 ≤ d by omega)
  have md := u.weaken hm
  have cost := ((u.add (u.weaken (by omega : 13 ≤ d))).add (md.mul (md.mul (u.weaken hn)))).add h2
  exact ⟨((h5.mul (cost.add h1)).add (u.weaken (by omega : 20 ≤ d))).pay (by omega),
    ((cost.add h5).add h1).pay (by omega)⟩

#print axioms width_price
#print axioms depth_price
end ConcreteF.Windows.Observe
