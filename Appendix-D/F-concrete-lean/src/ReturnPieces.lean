import ReturnFollow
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
theorem JoinedSide.constant
    (side : JoinedSide T A y c act D s w d q t b e α)
    (big : primeP ≤ e) (wr : w ≤ r) (dep : n ≤ d) (fee : loss e ≤ η) :
    placed T 1 s n r η side.second.f :=
  Family.relax T side.second.keep (pos big).le fee (fun _ =>
    Signed.add_mono _ _ dep (primeP_prime.pos.trans_le (side.big.trans side.width)) wr)

theorem JoinedSide.square
    (side : JoinedSide T A y c (Row.motion (X^2)) D s w d q t b e α)
    (big : primeP ≤ e) (wr : w ≤ r) (dep : n ≤ d) (fee : loss e ≤ η) :
    placed T (X^2) s n r η side.second.f :=
  take_shift (side.big.trans side.width) wr dep (pos big).le fee side.second.family

theorem JoinedSide.base
    (side : JoinedSide T A y c baseShift D s w d q t b e α)
    (big : primeP ≤ e) (wr : E w ≤ r) (wd : w ≤ n) (dep : n+2 ≤ d)
    (hy : Bdd omegaK w y) (fee : 4*loss e ≤ η) :
    Family T side.second.f (fun i => axisSet (baseAt y) i.val n (loss r)) η := by
  have nn := (pos big).le
  have hs := side.big.trans side.width
  have a := side.second.keep
  unfold placed at a
  rw [show Row.motion (1:RatFunc Ground) = Signed.moveConst by
    funext v; simp [Row.motion,Signed.moveConst]] at a
  have m := take_shift hs le_rfl le_rfl nn le_rfl side.second.family
  have fam : Family T side.second.f (shiftTests s w d) (loss e+loss e) :=
    Matching.union_family T a m nn nn
  exact raise_bound (base_from_shifts hs wr wd dep hy fam)
    (mul_nonneg (by norm_num) (add_nonneg nn nn)) (by linarith only [fee])

#print axioms JoinedSide.base
end ConcreteF.Windows.Regular
