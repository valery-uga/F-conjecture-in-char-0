import TagTwoAxes

/-! A single entry price pays for both side tests before the first width. -/
open scoped Classical
open ConcreteF.Final ConcreteF.Physical ConcreteF.TriEnergy ConcreteF.Motions
open ConcreteF.TriEnergy.Residual.FixedField
open ConcreteF.TriEnergy.Signed (workPrecision workError)
open ExplicitCurve (H E P Size)
noncomputable section
namespace ConcreteF.Windows.Regular
set_option maxHeartbeats 1050000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {u b : ℕ} {α η : ℝ}

def stage (u : ℕ) := jump 3 u
def baseLevel (u : ℕ) := LinearChild.loss (stage u)
def baseFee (b : ℕ) := jump 20 b
def baseDrift (b : ℕ) := LinearChild.loss (baseFee b)

theorem nested_cost (j w : ℕ) :
    H 8 (bothCost (jump (j+8))) w ≤ jump (j+11) w := by
  have a : H 0 (jump (j+8)) ≤ jump (j+9) := Support.higher (by omega)
  have b : bothCost (jump (j+8)) ≤ jump (j+10) :=
    fun n => ((H 0).mono a n).trans (Support.higher (by omega) _)
  exact ((H 8).mono b w).trans (Support.higher (by omega) _)

theorem base_level_bound (big : primeP ≤ u) (la : LinearChild.loss u ≤ α) (ha : α ≤ 1) :
    baseLevel u ≤ level u α ∧ baseLevel u ≤ (E u:ℝ)⁻¹ ∧ baseLevel u ≤ 1 := by
  have a := big.trans (E.grows _)
  have z : P (E u) ≤ stage u := (P_le_jump 0 _).trans
    (((jump 0).mono (E_le_jump 0 _)).trans (jump_comp (by decide) (by decide)))
  exact ⟨(WordEst.inv_mono (p100 (a.trans (P.grows _))) z).trans (level_bound big la ha).2.2,
    WordEst.inv_mono (p100 a) ((P.grows _).trans z),LinearChild.top (big.trans ((jump 3).grows _))⟩

theorem base_charge (big : primeP ≤ u) (le : u ≤ b)
    (la : LinearChild.loss u ≤ α) (he : LinearChild.loss b ≤ η) :
    frameSize (stage u) ≤ baseFee b ∧
    baseDrift b ≤ workPrecision (baseLevel u) α (starRate (stage u)) η ∧
    baseDrift b ≤ workError (baseLevel u) α (starRate (stage u)) η := by
  have hi := big.trans ((jump 3).grows _)
  have e : E (frameSize (stage u)) ≤ jump 8 b := by
    have v : starInput (stage u) ≤ jump 4 b :=
      (star_paid hi).trans (Price.budget ((jump 3).mono le))
    exact Price.budget (Price.budget (Price.budget (Price.budget v)))
  let z := jump 8 b
  have xl : frameSize (stage u) ≤ z := (E.grows _).trans e
  have zbig := (frame_big hi).trans xl
  have line := WordEst.inv_mono (p100 (frame_big hi)) xl
  have tx := (frame_le _).trans xl
  have h1 : LinearChild.loss z ≤ baseLevel u := WordEst.inv_mono (p100 hi) tx
  have h2 := (WordEst.inv_mono (p100 big) (((jump 3).grows _).trans tx)).trans la
  have h3 := line.trans (star_precision hi)
  have h4 := (WordEst.inv_mono (p100 (big.trans le)) ((jump 8).grows b)).trans he
  have large : P z ≤ baseFee b := (P_le_jump 0 _).trans (jump_comp (by decide) (by decide))
  have zp : (0:ℝ) < z := Nat.cast_pos.mpr (primeP_prime.pos.trans_le zbig)
  have cost (n : ℕ) (hn : n ≤ 125) : baseDrift b ≤ ((z:ℝ)^n)⁻¹ := by
    apply inv_anti₀ (pow_pos zp _)
    exact_mod_cast (Row.Sc.pow_le_P (p100 zbig) hn).trans large
  exact ⟨xl.trans ((P.grows _).trans large),
    (cost 103 (by decide)).trans (Signed.precision_lower (million zbig) h1 h2 h3 h4),
    (cost 51 (by decide)).trans (Signed.tolerance_lower (million zbig) h1 h2 h3 h4)⟩

#print axioms base_charge
end ConcreteF.Windows.Regular
