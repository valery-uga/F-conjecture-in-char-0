import ReturnBase
open RationalSections.LabelHeight (isSection)

/-! The second localized direction keeps the same constant-motion tests. -/
open scoped Classical
open ConcreteF.Final ConcreteF.Physical ConcreteF.Motions ConcreteF.TriEnergy
open ConcreteF.TriEnergy.Residual.FixedField
open ConcreteF.TriEnergy.Signed (atCore workPrecision workError)
open ConcreteF.JointWindow (UnitVector Across)
open ConcreteF.TwoCenter (dilation)
open ConcreteF.LinearChild (loss pos top)
open ExplicitCurve (H E P Size)
noncomputable section
namespace ConcreteF.Windows.Regular
set_option maxHeartbeats 1150000
set_option maxRecDepth 4800
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {T : Table Ground} {p x r s w : ℕ} {τ δ η ρ : ℝ}
  {f : ↥(sites s) → T.Point → ℝ} {g : T.Point → ℝ} {h z : RatFunc Ground}
variable {u b : ℕ} {act : Ground → Posn Ground} {D : Groundˣ → Posn Ground}
  {A : T.Active → Prop} {α β : ℝ}

variable {j : ℕ} (K : Size)

open ConcreteF.SecondChart (Good Bdd gT sec)
variable {a y c : Pt Ground} {j : ℕ}

open Observe
variable {d n l : ℕ}
def seedOne (u : ℕ) := jump 590 u
def seedTwo (u : ℕ) := jump 600 u
def matchSeed (u : ℕ) := jump 610 u
def payOne (b : ℕ) := jump 170 b
def payTwo (b : ℕ) := jump 10 b
def payStart (b : ℕ) := jump 400 b

theorem return_rates (big : primeP ≤ u) :
    planeLevel (seedOne u) ≤ commonLevel u ∧
    planeLevel (seedTwo u) ≤ planeOut (seedOne u) ∧
    loss (matchSeed u) ≤ planeOut (seedTwo u) ∧
    loss (matchSeed u) ≤ planeOut (seedOne u) ∧
    loss (matchSeed u) ≤ commonLevel u ∧
    loss (matchSeed u) ≤ highLevel u := by
  have h : E (starIndex u) ≤ seedOne u :=
    (E_le_jump 585 _).trans ((jump_twice _ _).trans (jump_order (by decide : 586 ≤ 590) _))
  have k : jump 135 (seedOne u) ≤ seedTwo u := jump_comp (by decide) (by decide)
  have l : jump 135 (seedTwo u) ≤ matchSeed u := jump_comp (by decide) (by decide)
  have m := k.trans (jump_order (by decide : 600 ≤ 610) _)
  have n := h.trans (jump_order (by decide : 590 ≤ 610) _)
  have a := p100 (big.trans (((jump 585).grows _).trans (E.grows _)))
  have b := p100 (big.trans (((jump 590).grows _).trans ((jump 135).grows _)))
  exact ⟨WordEst.inv_mono a (h.trans (((jump 130).grows _).trans ((jump 3).grows _))),
    WordEst.inv_mono b (k.trans (((jump 130).grows _).trans ((jump 3).grows _))),
    WordEst.inv_mono (p100 (big.trans (((jump 600).grows _).trans ((jump 135).grows _)))) l,
    WordEst.inv_mono b m,WordEst.inv_mono a n,
    WordEst.inv_mono (p100 (big.trans ((jump 200).grows _))) (jump_order (by decide : 200 ≤ 610) _)⟩

#print axioms return_rates
end ConcreteF.Windows.Regular
