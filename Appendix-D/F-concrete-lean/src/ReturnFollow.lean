import ReturnRates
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

theorem JoinedSide.follow
    (side : JoinedSide T A y c act D s w d q t b e α)
    (core : Core T) (big : primeP ≤ p) (low : jump 1000 p ≤ e) (eb : e ≤ b)
    (er : e ≤ r) (room : r ≤ actionDepth) (sr : s ≤ r)
    (wr : w ≤ r) (dep : E (E r) ≤ d)
    (nz : sec c-sec y ≠ 0) (lin : isSection (sec c-sec y))
    (dir : sec c-sec y ∈ opSet omegaK (jump 200 p))
    (hf : placed T (sec c-sec y) s (E (E r)) r (initialRate p) f)
    (sub : ∀ v i, B v i → A i) (cert : ∀ i, A i → Cert (plane p) (T.colors i))
    (l : highLevel p ≤ τ) (m : τ ≤ planeOut q) (k : τ ≤ planeOut t)
    (track : Tracks T B f τ β) :
    Tracks T B side.second.f τ
      (β+(α+loss q+loss q)+loss p+(α+loss q+loss q+3*loss t+loss t)+loss p) := by
  have hp := big.trans ((jump 1000).grows _)
  have pe := hp.trans low
  have pb := pe.trans eb
  have be : loss b ≤ initialRate p := WordEst.inv_mono (p100 hp) (low.trans eb)
  have ee : loss e ≤ initialRate p := WordEst.inv_mono (p100 hp) low
  have mid := primeP_prime.pos.trans_le side.big
  have ht := tracks_transfer core big (low.trans er) room sr nz lin dir hf
    (Positive.Family.relax T side.first.keep (pos pb).le be
      (fun _ => Signed.add_mono _ _ (dep.trans side.depth) mid (side.width.trans wr)))
    sub cert l m track side.first.cover
  exact tracks_transfer core big (low.trans er) room sr one_ne_zero
    ⟨0,1,by simp [RationalSections.LabelHeight.lin]⟩ (opSet_one _ _)
    (take_shift side.big (side.width.trans wr) (dep.trans side.depth) (pos pb).le be side.first.family)
    (Positive.Family.relax T side.second.keep (pos pe).le ee
      (fun _ => Signed.add_mono _ _ dep (mid.trans_le side.width) wr))
    sub cert l k ht side.second.cover

#print axioms JoinedSide.follow
end ConcreteF.Windows.Regular
