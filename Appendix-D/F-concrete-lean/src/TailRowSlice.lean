import TailMatchData

/-! Continuation version of TagRowSlice. Only the depth of subsequent requests depends on the tail. -/
open scoped Classical
open ConcreteF.Final ConcreteF.Physical ConcreteF.TriEnergy ConcreteF.Motions
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.TriEnergy.Positive (Family singles)
open ConcreteF.TriEnergy.Signed (atCore moveConst)
open ConcreteF.LinearChild (loss pos top)
open ConcreteF.SecondChart (Good Bdd sec gT pole)
open RatFunc (C)
open ExplicitCurve (E)
noncomputable section
namespace ConcreteF.Windows.Regular
set_option maxHeartbeats 920000
set_option maxRecDepth 4800
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
open ConcreteF.Windows
variable (K : ExplicitCurve.Size)
variable {T : Table Ground} {s d p u b r j : ℕ} {x y z : Pt Ground} {η : ℝ}
    {f : ↥(sites s) → T.Point → ℝ}

structure RowSliceTail (T : Table Ground) (p u b r j : ℕ) where
  y : ↥(sites r) → T.Point → ℝ
  constants : Family T y (singles moveConst (sites r) (E (E r)) r) (fineDrift b)
  turns : ∀ m c : Ground, C m ∈ opSet omegaK (p+4) → C c ∈ opSet omegaK (p+4) →
    Family T y (scalarsAt (rowOp m c) r r (rise K (j+5) r)) (fineDrift b)
  cover : mass T.wt (emptyAt T (childAt T p) y (directionLevel u)) ≤ 7*loss u

theorem row_slice_tail (big : primeP ≤ p) (le : p ≤ u) (later : u ≤ b)
    (large : primeP ≤ s) (low : E s ≤ d) (beginAt : p+5 ≤ d) (dr : E d ≤ r)
    {n : ℕ} (fit : rise K (j+5) r+2 ≤ n)
    (fam : Family T f (centered s d n) (8*loss (rowCost b)))
    (cover : mass T.wt (emptyAt T (childAt T p) f (rowLevel u)) ≤ 7*loss u) :
    Nonempty (RowSliceTail K T p u b r j) := by
  have dd := large.trans ((E.grows _).trans low)
  have db := (E.grows _).trans dr
  have sr := (E.grows _).trans (low.trans db)
  have hi := big.trans le
  have top := hi.trans later
  have l := WordEst.inv_mono (p100 (top.trans ((jump 150).grows _)))
    (jump_order (by decide : 150 ≤ 160) b)
  have cost : loss (rowCost b) ≤ loss (inputBudget b) := l
  have nn := pos (top.trans ((jump 160).grows b))
  have z := (match_paid hi later).2.1
  have price : 3*(8*loss (rowCost b)) ≤ fineDrift b := by
    unfold fineDrift
    linarith only [cost,z]
  have small : 8*loss (rowCost b) ≤ fineDrift b := by
    have positive : 0 < loss (rowCost b) := nn
    linarith only [positive,price]
  have dep : E (E r) ≤ n :=
    (Price.budget (E_le_jump 0 r)).trans ((rise_ge K _ _).trans ((rise_order K (by omega : 0+1 ≤ j+5) _).trans
      ((Nat.le_add_right _ 2).trans fit)))
  refine ⟨⟨Positive.pad (siteMap sr) f,pad_constant sr dd db dep (by positivity) small
    (keep_constant (by positivity) fam),?_,pad_cover sr (fun _ a => a) (match_level hi).1 cover⟩⟩
  intro m c hm hc
  have w := Positive.Family.relax T fam (by positivity) le_rfl
    (centered_narrow (primeP_prime.pos.trans_le dd) fit)
  have a := change_center big beginAt (db.trans ((rise K (j+5)).grows _)) hm hc w
  exact pad_scalar sr (dd.trans (E.grows _)) dr le_rfl (by positivity) price a


#print axioms row_slice_tail
end ConcreteF.Windows.Regular
