import ReturnPieces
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
variable {q t e : ℕ} {B : ↥(sites s) → T.Active → Prop}

open ConcreteF.TriEnergy.Positive (Family singles)
open RatFunc (X)
theorem retain_turns (big : primeP ≤ w) (wl : w ≤ l) (nd : n ≤ d)
    (nn : 0 ≤ ρ) (pr : 2*ρ ≤ η)
    (fam : Family T f (retained y c s w d) ρ) :
    Family T f (fun i => torus y c i.val n (loss l)) η := by
  have h (D : Groundˣ → Posn Ground) (side : D = dilation (sec y) ∨ D = parentRow y c) :
      Family T f (fun i => Signed.extMul D {i.val} (loss l) n) ρ :=
    Family.relax T (project_retained big wl nd nn le_rfl fam side) nn le_rfl
      (fun _ => Finset.subset_union_right)
  exact raise_bound (Matching.union_family T (h _ (.inl rfl)) (h _ (.inr rfl)) nn nn)
    (add_nonneg nn nn) (by rwa [←two_mul])

theorem retain_direction (big : primeP ≤ w) (wl : w ≤ l) (nd : n ≤ d)
    (nn : 0 ≤ ρ) (pr : ρ ≤ η)
    (fam : Family T f (retained y c s w d) ρ) :
    placed T (sec c-sec y) s n l η f :=
  Family.relax T fam nn pr (fun _ =>
    Finset.Subset.trans (Signed.add_mono _ _ nd (primeP_prime.pos.trans_le big) wl)
      Finset.subset_union_left)

#print axioms retain_turns
end ConcreteF.Windows.Regular
