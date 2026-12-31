import AlignedWindows
import VecClipRates

/-!
# Cost of the two place comparisons

One seed pays for both a list of labels and the reciprocal level. The
width and the number of places need not be known for the row exclusion.
The further size used for weak approximation and averaging is explicit.
-/
open scoped Classical
open ExplicitCurve (P E)
open ConcreteF.Final ConcreteF.Physical ConcreteF.TriEnergy ConcreteF.TriEnergy.Positive
noncomputable section
namespace ConcreteF.Windows
namespace Price
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096

variable {u : ℕ} {τ : ℝ}

theorem big (h : primeP ≤ u) : 2^34 ≤ u :=
  (show 2^34 ≤ 2^816 by decide +kernel).trans (primeP_large.le.trans h)

theorem large (h : primeP ≤ u) : 256 ≤ u :=
  (by decide : 256 ≤ 2^34).trans (big h)

theorem loss (h : primeP ≤ u) : (u:ℝ)⁻¹ ≤ tol/4/4 := by
  have g : (2:ℝ)^34 ≤ u := by exact_mod_cast big h
  exact (inv_anti₀ (by norm_num : (0:ℝ) < 2^34) g).trans (by norm_num [tol,allowance])

theorem loss' (h : primeP ≤ u) : (u:ℝ)⁻¹ ≤ tol/4 :=
  (loss h).trans (by norm_num [tol,allowance])

theorem level (hu : primeP ≤ u) (h : (u:ℝ)⁻¹ ≤ τ) :
    ((u:ℝ)^6)⁻¹ ≤ separationLevel τ (tol/4) := by
  have l := large hu
  have xp : (0:ℝ) < u := Nat.cast_pos.mpr (by omega)
  have tp : 0 < τ := lt_of_lt_of_le (by positivity) h
  have dp : 0 < tol/4 := by have := allowance_pos; unfold tol; positivity
  have lu : separationL τ (tol/4) ≤ (u:ℝ)^4 :=
    clip_ceiling_upper (by omega) h (loss' hu) (by norm_num) (by exact_mod_cast (by omega : 16 ≤ u))
  have lp : 0 < separationL τ (tol/4) :=
    lt_of_lt_of_le (by positivity) (Nat.le_ceil (16/((tol/4)*τ^2)))
  rw [separationLevel,le_div_iff₀ (by positivity : 0 < 2*separationL τ (tol/4))]
  have q : (2:ℝ) ≤ u := by exact_mod_cast (by omega : 2 ≤ u)
  calc
    _ ≤ ((u:ℝ)^6)⁻¹ * (u*(u:ℝ)^4) := by gcongr
    _ = (u:ℝ)⁻¹ := by field_simp
    _ ≤ τ := h

theorem mass_lower (hu : primeP ≤ u) (h : (u:ℝ)⁻¹ ≤ τ) :
    ((u:ℝ)^13)⁻¹ ≤ budgetMass τ := by
  have l := large hu
  have xp : (0:ℝ) < u := Nat.cast_pos.mpr (by omega)
  have dp : 0 < tol/4/4 := by have := allowance_pos; unfold tol; positivity
  calc
    _ = (u:ℝ)⁻¹ * (((u:ℝ)^6)⁻¹)^2 := by field_simp
    _ ≤ budgetMass τ :=
      mul_le_mul (loss hu) (pow_le_pow_left₀ (by positivity) (level hu h) 2)
        (sq_nonneg _) dp.le

theorem enough (hu : primeP ≤ u) (h : (u:ℝ)⁻¹ ≤ τ) : (budgetMass τ)⁻¹ ≤ (P u:ℝ) := by
  have l := large hu
  have xp : (0:ℝ) < u := Nat.cast_pos.mpr (by omega)
  have e := inv_anti₀ (by positivity) (mass_lower hu h)
  rw [inv_inv] at e
  exact e.trans (by exact_mod_cast Row.Sc.pow_le_P (by omega : 100 ≤ u) (by decide : 13 ≤ 125))

def need (u : ℕ) := Row.maxCost (P u)
def limit (u : ℕ) := P (need u)
def tests (u : ℕ) := E (E (limit u))
def drift (u : ℕ) (τ : ℝ) := separationError τ (tol/4) (Row.precisionAt (P u))

theorem need_ge (u : ℕ) : u ≤ need u :=
  (P.grows _).trans ((E.grows _).trans ((E.grows _).trans (E.grows _)))

theorem rates (hu : primeP ≤ u) (h : (u:ℝ)⁻¹ ≤ τ) :
    ((need u:ℝ)^8)⁻¹ ≤ drift u τ ∧ Tree.levels (drift u τ / 2) ≤ limit u := by
  have l := large hu
  have gt := need_ge u
  have q := l.trans gt
  have a : (need u:ℝ)⁻¹ ≤ (u:ℝ)⁻¹ :=
    inv_anti₀ (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr gt)
  have e : (need u:ℝ)⁻¹ ≤ Row.precisionAt (P u) :=
    Row.precision_lower ((show 100 ≤ u by omega).trans (P.grows _))
  exact ⟨sep_error_lower q (a.trans h) (a.trans (loss' hu)) e,
    (sep_levels_le q (a.trans h) (a.trans (loss' hu)) e).trans
      (Row.Sc.pow_le_P (by omega) (by decide))⟩

theorem budget {i z : ℕ} (h : z ≤ jump i u) : E z ≤ jump (i+1) u :=
  (E.mono h).trans ((E_le_jump i _).trans (jump_twice _ _))

theorem tests_le (u : ℕ) : tests u ≤ jump 6 u := by
  have a : P u ≤ jump 0 u := P_le_jump 0 _
  have b : need u ≤ jump 3 u := budget (budget (budget a))
  have c : limit u ≤ jump 4 u := (Budget.ground_le_E _).trans (budget b)
  exact budget (budget c)

theorem room (hu : u ≤ depth 999993) : tests u ≤ depth 999994 :=
  (tests_le u).trans (((jump 6).mono hu).trans (jump_depth (by decide) (by decide)))

theorem action (hu : u ≤ depth 999993) : Row.maxCost (P u) ≤ actionDepth :=
  (P.grows (need u)).trans ((E.grows _).trans ((E.grows _).trans
    ((room hu).trans (budgetAt_le (by decide : 999994 ≤ 999997)))))

#print axioms enough
#print axioms rates
#print axioms room
#print axioms action
end Price
end ConcreteF.Windows
