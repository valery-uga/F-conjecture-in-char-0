import StarsProfilePair

open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.TriEnergy
noncomputable section
namespace ConcreteF.Row

variable {H k B J Y : Type*} [Fintype H] [Fintype B] [Fintype J] [Fintype Y]

abbrev Pr (H : Type*) := H → Fin 4 → ℝ
def freq (p : H → Fin 4 → B → ℝ) (b : B) : Pr H := fun i c => p i c b

def distance (u v : Pr H) := ∑ i, ∑ c, |u i c - v i c|
def thick (a : ℝ) (P Q : Pr H → Prop) : Prop :=
  ∀ u v, P u → distance u v < a → Q v

structure Spot (H k : Type*) where
  r : H
  t : k

structure Witness (H k : Type*) extends Spot H k where
  c : Fin 4

def Seen (X : H → k → B → Fin 4) (W : J → Witness H k) (b : B) :=
  ∀ j, X (W j).r (W j).t b = (W j).c

def Named (W : J → Witness H k) (a : ℝ) (p : Pr H) :=
  ∀ j, a ≤ p (W j).r (W j).c

def Crowded (X : H → k → B → Fin 4) (S : Y → Spot H k) (M : ℕ) (b : B) :=
  M < (Finset.univ.filter fun y => X (S y).r (S y).t b ≠ 0).card

def High (W : J → Witness H k) (a Θ : ℝ) (u : Pr H) :=
  Named W a u ∧ Θ < ∑ i, u i 3

/-- Every prescribed mark with scalar coordinate in U can be tested. -/
def Comparison (μ : B → ℝ) (X : H → k → B → Fin 4) (p : H → Fin 4 → B → ℝ)
    (U : Finset k) (a e : ℝ) :=
  ∀ i c t, t ∈ U → ∀ P Q : Pr H → Prop, thick a P Q →
    wgt μ (fun b => flag (P (freq p b)) * flag (X i t b = c)) ≤
      wgt μ (fun b => flag (Q (freq p b)) * p i c b) + e

def Counts (μ : B → ℝ) (p : H → Fin 4 → B → ℝ) (W : J → Witness H k)
    (a : ℝ) (c : Fin 4) :=
  ∀ Q : B → Prop, (∀ b, Q b → Named W a (freq p b)) →
    wgt μ (fun b => flag (Q b) * ∑ i, p i c b) ≤ 2/a^2

end ConcreteF.Row
