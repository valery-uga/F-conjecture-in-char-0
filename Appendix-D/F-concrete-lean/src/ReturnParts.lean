import ReturnAligned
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
variable {v : ℕ}

variable {w₁ d₁ w₂ d₂ : ℕ}

theorem return_parts
    (left : JoinedSide T A y c baseShift (parentRow y c) s w₁ d₁
      (seedOne u) (seedTwo u) (payOne b) (payTwo b) (45*loss u))
    (right : JoinedSide T A y c (Row.motion (X^2)) (dilation (sec y)) s w₂ d₂
      (seedOne u) (seedTwo u) (payOne b) (payTwo b) (45*loss u))
    (core : Core T) (big : primeP ≤ p) (pu : p+3 ≤ u)
    (low : jump 1010 (matchSeed u) ≤ b)
    (ev : payTwo b ≤ v) (vs : v ≤ s) (sw : s ≤ w) (ww : w ≤ w₁)
    (wr : E w₁ ≤ r) (wr' : w₂ ≤ r) (room : r ≤ actionDepth)
    (dep : rise K (j+14) r ≤ d) (dep₁ : rise K (j+14) r + 2 ≤ d₁)
    (dep₂ : rise K (j+14) r ≤ d₂) (dep₃ : rise K (j+14) r ≤ n)
    (h : Good a y c) (hy : Bdd omegaK p y) (hc : Bdd omegaK p c)
    (base : Affine T p u v n η) (nn : 0 ≤ η) (fee : η ≤ loss (payTwo b))
    (fam : Family T f (retained y c s w d) ρ) (posρ : 0 ≤ ρ) (pr : ρ ≤ 2*loss (payTwo b))
    (cert : ∀ i, A i → Cert (plane p) (T.colors i)) :
    Nonempty (Parts K T (marked T A u f) y c j (matchSeed u) b r (110*loss u)) := by
  have pl : p ≤ u := by omega
  have hi := big.trans pl
  have um : u ≤ matchSeed u := (jump 610).grows _
  have hm := hi.trans um
  have me : jump 1000 (matchSeed u) ≤ payTwo b :=
    (jump_order (by decide : 1000 ≤ 1010) _).trans (low.trans ((jump 10).grows _))
  have em : payTwo b ≤ payOne b := jump_order (by decide : 10 ≤ 170) _
  have pe := hm.trans (((jump 1000).grows _).trans me)
  have ew := ev.trans (vs.trans sw)
  have pw := pe.trans ew
  have w1 := (E.grows _).trans wr
  have rr := ww.trans w1
  have sr := sw.trans rr
  have er := ew.trans rr
  have hl := (Nat.le_add_right _ 2).trans dep₁
  obtain ⟨d0,dl⟩ := piece_depth K j r
  obtain ⟨rate,_⟩ := rates4 hm low (show jump 5 b ≤ payTwo b from jump_order (by decide : 5 ≤ 10) _)
  have rate' : loss (budget3 b) ≤ initialRate (matchSeed u) :=
    WordEst.inv_mono (p100 (hm.trans ((jump 1000).grows _)))
      ((jump_order (by decide : 1000 ≤ 1010) _).trans (low.trans
        ((E.grows _).trans ((E.grows _).trans (E.grows _)))))
  have hp : 0 < loss (payTwo b) := pos pe
  have cost : 4*loss (payTwo b) ≤ loss (budget3 b) := by linarith only [hp,rate]
  have small : loss (payTwo b) ≤ loss (budget3 b) := by linarith only [hp,cost]
  have first := retain_direction pw rr (d0.trans dep) posρ
    (show ρ ≤ initialRate (matchSeed u) from
      (show ρ ≤ loss (budget3 b) by linarith only [pr,cost,hp]).trans rate') fam
  have tl := side_aligned left core big pu me em er room sr w1 (d0.trans hl) h hy hc first cert
  have tr := side_aligned right core big pu me em er room sr wr' (d0.trans dep₂) h hy hc first cert
  obtain ⟨g,hg,tg⟩ := return_affine K core big pl (me.trans ev) vs sr room dep₃ base nn
    (show η+η ≤ loss (budget3 b) by linarith only [fee,hp,cost]) rate'
    (fun k i h => cert i h.1) (left.constant pe w1 (d0.trans hl) (small.trans rate')) tl
  have pu1 := pl.trans (um.trans (((jump 1000).grows _).trans (me.trans (ew.trans ww))))
  have top := (rise K (j+14)).grows r
  refine ⟨⟨f,left.second.f,g,right.second.f,
    retain_turns pw (rr.trans ((E.grows _).trans (E.grows _))) (dl.trans dep) posρ
      (show 2*ρ ≤ loss (budget3 b) by linarith only [pr,cost]) fam,
    left.base pe wr (w1.trans top) dep₁ (hy.mono pu1) cost,hg,
    right.square pe wr' dep₂ small,?_,?_,?_,?_⟩⟩
  · have lev := (return_rates hi).2.2.2.2.1
    have no : ∀ i, ¬∃ k, marked T A u f k i ∧ atCore T (f k) i < loss (matchSeed u) :=
      fun _ ⟨_,on,bad⟩ => bad.not_ge (lev.trans on.2)
    simp [Tracks,mass,no]
    exact (pos hi).le
  · exact tl.trans (by linarith only [pos hi])
  · have inv : loss (matchSeed u) ≤ loss u := WordEst.inv_mono (p100 hi) um
    exact tg.trans (by linarith only [pos hi,inv])
  · exact tr.trans (by linarith only [pos hi])

#print axioms return_parts
end ConcreteF.Windows.Regular
