import ReturnProject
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
structure JoinedSide (T : Table Ground) (A : T.Active → Prop)
    (y c : Pt Ground) (act : Ground → Posn Ground) (D : Groundˣ → Posn Ground)
    (s w d q t b e : ℕ) (α : ℝ) where
  mid : ℕ
  dep : ℕ
  big : primeP ≤ mid
  width : mid ≤ w
  depth : d ≤ dep
  first : PairSupply T A (Row.motion 1) D (sec c-sec y) s mid dep (planeOut q)
    (α+loss q+loss q) (loss b)
  second : PairSupply T A act D 1 s w d (planeOut t)
    (α+loss q+loss q+3*loss t+loss t) (loss e)

variable {q t e : ℕ}

theorem return_branch (core : ChartCore T)
    (big : primeP ≤ p) (early : p+18 ≤ q) (qt : q ≤ t)
    (te : t ≤ e) (eb : planeCost e ≤ b) (later : planeCost b ≤ w)
    (high : primeP ≤ s) (low : E s ≤ w)
    (h : Good a y c) (ha : Bdd omegaK p a) (hy : Bdd omegaK p y) (hc : Bdd omegaK p c)
    (sub : ∀ i, A i → LinearChild.shared T p (gT h) i)
    (choice : act = baseShift ∨ act = Row.motion (RatFunc.X^2))
    (ax : Signed.Scales act D) (ax1 : Signed.Scales (Row.motion 1) D)
    (comm : ∀ u v, Commute (Row.motion 1 u) (act v))
    (nn : 0 ≤ ρ) (pr : ρ ≤ 2*loss (planeCost b))
    (inp : Positive.Family T f (Signed.targets (Row.motion (sec c-sec y)) D (sites s)
      (loss w) (rise K (j+401) w) w) ρ)
    (cf : mass T.wt (emptyAt T A f (planeLevel q)) ≤ α)
    (lev : planeLevel t ≤ planeOut q)
    (room : rise K (j+401) w ≤ actionDepth) :
    ∃ l, w ≤ l ∧ rise K j l ≤ rise K (j+401) w ∧
      Nonempty (JoinedSide T A y c act D s l (rise K j l) q t b e α) := by
  have lin : isSection (sec c-sec y) := by
    refine ⟨c.1-y.1,c.2-y.2,?_⟩
    simp only [sec,RationalSections.LabelHeight.lin,map_sub]
    ring
  have dir := opSet_mono _ ((by omega : p+3 ≤ q).trans
    (((jump 130).grows q).trans ((jump 3).grows _))) (SecondChart.side_mem hy hc)
  have eb' := ((jump 155).grows e).trans eb
  have bw := ((jump 155).grows b).trans later
  have sub' := fun i (v : A i) => (sub i v).1
  obtain ⟨r,wr,kr,⟨one⟩⟩ := constant_step (j:=j+280) K core.core ax1
    (sub_ne_zero.mpr h.sec_ne.2.2) lin dir big (by omega) (qt.trans (te.trans eb')) later
    high low sub' nn pr inp cf room
  have cap := kr.trans room
  have pe := (big.trans (by omega : p ≤ e)).trans ((jump 155).grows _)
  have small : loss b ≤ 2*loss (planeCost e) :=
    (WordEst.inv_mono (p100 pe) eb).trans (show loss (planeCost e) ≤ 2*loss (planeCost e) by linarith only [show 0 < loss (planeCost e) from pos pe])
  have er := eb.trans (bw.trans wr)
  have cv : mass T.wt (emptyAt T A one.f (planeLevel t)) ≤ α+loss q+loss q := by
    refine (mass_mono T.wt_nn ?_).trans one.cover
    exact fun i v => ⟨v.1,fun ⟨k,hk⟩ => v.2 ⟨k,lev.trans hk⟩⟩
  obtain ⟨l,rl,kl,⟨two⟩⟩ := side_step K core.core ax comm big (by omega) te er
    high (low.trans wr) sub' (pos (pe.trans eb)).le small one.family cv cap
    (side_full K core big (early.trans qt) te er h ha hy hc sub choice cap)
  exact ⟨l,wr.trans rl,kl.trans kr,⟨⟨r,_,pe.trans er,rl,kl,one,two⟩⟩⟩

#print axioms return_branch
end ConcreteF.Windows.Regular
