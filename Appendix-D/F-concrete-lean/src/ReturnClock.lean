import ReturnParts
open RationalSections.LabelHeight (isSection)

/-! Pay for the test depth of the original plane inside the transformed chart. -/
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
variable {q t e : ℕ} {B : ↥(sites s) → T.Active → Prop}

open ConcreteF.TriEnergy.Positive (Family singles)
open RatFunc (X)
variable {v : ℕ}

variable {w₁ d₁ w₂ d₂ : ℕ}


def afterChart (K : Size) := rise K 960
def insideWidth (s : ℕ) := E (E (E s))

theorem after_price (x : ℕ) :
    rise (afterChart K) 1269 x ≤ rise K 1271 x := by
  rw [rise_eq (afterChart K)]
  exact ((H 1269).mono (rise_order K (by decide : 960 ≤ 1270)) x).trans
    (rise_next K (by decide) _)

theorem after_depth (big : primeP ≤ x) :
    rise K 851 (E x) + 3 ≤ rise (afterChart K) 1 x := by
  have h : rise K 851 (E x) + 3 ≤ afterChart K (E x) :=
    (Nat.add_le_add le_rfl (by decide : 3 ≤ 9)).trans
      (rise_prep K ((p100 big).trans (E.grows _)) (by decide : 851 < 960))
  rw [rise_eq (afterChart K)]
  exact h.trans ((ExplicitCurve.pays_call (H 0) _ _).trans
    (((H 0 (afterChart K)).mono (Pencil.E_size (afterChart K) 0 x)).trans
      (Pencil.twice_size (afterChart K) 0 x)))

theorem inside_price (x : ℕ) :
    rise (afterChart K) 1 (insideWidth x) ≤ rise (afterChart K) 10 x :=
  ((rise (afterChart K) 1).mono (Price.budget (Price.budget (E_le_jump 0 _)))).trans
    (rise_after (afterChart K) (by decide) (by decide))

theorem return_cap (x : ℕ) :
    K (advance5 x) ≤ rise K 0 (advance5 x) ∧
    rise K 0 (advance5 x) ≤ rise K 14 x := by
  have cap : advance5 x ≤ jump 5 x :=
    (Price.budget (Price.budget (Price.budget (Price.budget (E_le_jump 0 _))))).trans
      (jump_order (by decide) _)
  refine ⟨?_,((rise K 0).mono cap).trans (rise_after K (by decide) (by decide))⟩
  rw [rise_eq]
  exact ExplicitCurve.pays_call _ _ _

#print axioms after_depth
end ConcreteF.Windows.Regular

