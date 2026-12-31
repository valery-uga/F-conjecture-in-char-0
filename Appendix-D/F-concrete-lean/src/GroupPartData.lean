import GroupAligned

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

def budget3 (b : ℕ) := E (advance2 b)

structure Piece (T : Table Ground) (B : T.Active → Prop) (u b r : ℕ)
    (Y : ↥(sites r) → Finset (Posn Ground)) where
  f : ↥(sites r) → T.Point → ℝ
  family : Family T f Y (loss (budget3 b))
  const : Family T f (singles moveConst (sites r) (E (E r)) r) (initialRate (jump 210 u))
  cov : mass T.wt (emptyAt T B f (loss (jump 210 u))) ≤ 12*loss u

theorem rates4 (big : primeP ≤ u) (low : jump 1010 u ≤ b)
    (early : jump 5 b ≤ w) :
    16*loss w ≤ loss (budget3 b) ∧ loss (budget3 b) ≤ initialRate (jump 210 u) := by
  have ub := ((jump 1010).grows _).trans low
  have hi := big.trans ub
  have used : budget3 b ≤ jump 2 b := Price.budget (Price.budget (E_le_jump 0 _))
  have pay : P (budget3 b) ≤ w :=
    ((P_le_jump 0 _).trans (((jump 0).mono used).trans (jump_comp (by decide) (by decide)))).trans early
  have up : b ≤ budget3 b := (E.grows _).trans ((E.grows _).trans (E.grows _))
  have fee := multiplied_inv (hi.trans up) ((by decide : 16 ≤ 100).trans (p100 (hi.trans up))) pay
  have hi' := big.trans (((jump 210).grows _).trans ((jump 1000).grows _))
  exact ⟨by simpa using fee,WordEst.inv_mono (p100 hi')
    ((jump_comp (by decide : 1000 < 1010) (by decide : 210 < 1010)).trans (low.trans up))⟩

theorem piece_depth (j r : ℕ) :
    E (E r) ≤ rise K (j+14) r ∧
    rise K (j+9) (advance2 r) ≤ rise K (j+14) r := by
  have p := Price.budget (E_le_jump 0 r)
  exact ⟨p.trans ((jump_order (by omega : 1 ≤ j+14) r).trans (rise_ge K _ _)),
    ((rise K _).mono p).trans (rise_after K (by omega) (by omega))⟩

theorem Piece.assigned {d : ℕ} {h : Good x y z} (a : MatchDataTail K T B h u d r j)
    (core : Core T) (big : primeP ≤ p) (le : p ≤ u) (later : jump 1010 u ≤ d)
    (low : d ≤ r) (room : r ≤ actionDepth) (sub : ∀ i, B i → Cert (plane p) (T.colors i))
    {Y : ↥(sites r) → Finset (Posn Ground)} (f : Piece T B u b r Y) :
    Tracks T (a.assigned K) f.f (loss (jump 210 u)) (34*loss u) :=
  (a.aligned K core big le later low room sub f.const f.cov).weaken (fun _ _ h => h) le_rfl
    (by linarith only [pos (big.trans le)])

#print axioms Piece.assigned
end ConcreteF.Windows.Regular
