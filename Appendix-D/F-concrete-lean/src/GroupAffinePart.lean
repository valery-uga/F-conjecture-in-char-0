import GroupPartData

/-! Continuation version of TagMatchData. Only the depth of subsequent requests depends on the tail. -/
open scoped Classical
open RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.Physical ConcreteF.TriEnergy ConcreteF.Motions
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.TriEnergy.Positive (Family conflict singles)
open ConcreteF.TriEnergy.Signed (atCore moveConst)
open ConcreteF.LinearChild (loss pos top)
open ConcreteF.SecondChart (Bdd Good sec)
open ConcreteF.TwoCenter (dilation)
open ExplicitCurve (E P)
noncomputable section
namespace ConcreteF.Windows.Regular
set_option maxHeartbeats 1200000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
open ConcreteF.Windows
variable (K : ExplicitCurve.Size)
variable {T : Table Ground} {p u b r j : ℕ} {η : ℝ}
    {B : T.Active → Prop} {x y z : Pt Ground}
open ConcreteF.Windows.Observe
open RatFunc (X C)
variable {w n s : ℕ}
theorem affine_piece (big : primeP ≤ p) (le : p ≤ u) (low : jump 1010 u ≤ b)
    (early : jump 5 b ≤ w) (plus : w ≤ s) (sr : s ≤ r) (dep : rise K (j+14) r ≤ n)
    (a : Affine T p u s n (loss w)) (sub : ∀ i, B i → Cert (plane p) (T.colors i)) :
    Nonempty (Piece T B u b r (lower r (rise K (j+9) (advance2 r)) (advance2 r))) := by
  have hi := big.trans le
  have high := hi.trans (((jump 1010).grows _).trans (low.trans (((jump 5).grows _).trans early)))
  have hs := high.trans plus
  obtain ⟨fee,pr⟩ := rates4 hi low early
  have nn := (pos high).le
  have bound := (piece_depth K j r).2.trans dep
  have up : s ≤ advance2 r := sr.trans ((E.grows _).trans (E.grows _))
  have c := a.const.lift sr (primeP_prime.pos.trans_le hs) up bound
  have l := a.linear.lift sr (primeP_prime.pos.trans_le hs) up bound
  have both := Matching.union_family T c l nn nn
  have cost : loss w+loss w ≤ loss (budget3 b) := by linarith only [nn,fee]
  refine ⟨⟨_,raise_bound both (add_nonneg nn nn) cost,?_,?_⟩⟩
  · have v := pad_move sr hs sr ((piece_depth K j r).1.trans dep) nn
      (show loss w ≤ initialRate (jump 210 u) from
        (le_add_of_nonneg_right nn).trans (cost.trans pr)) a.const
    unfold placed at v
    rwa [show Row.motion (1:RatFunc Ground) = moveConst by funext t; simp [Row.motion,moveConst]] at v
  have level : loss (jump 210 u) ≤ highLevel u :=
    WordEst.inv_mono (p100 (hi.trans ((jump 200).grows _))) (jump_order (by decide) _)
  exact (pad_cover sr sub level a.cover).trans (by linarith only [pos hi])

#print axioms affine_piece
end ConcreteF.Windows.Regular
