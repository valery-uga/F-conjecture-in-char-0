import TailQuadraticJoin

/-! Continuation version of TagQuadraticFrame. Only the depth of subsequent requests depends on the tail. -/
open scoped Classical
open ExplicitCurve (E P)
open RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy ConcreteF.Physical
open ConcreteF.Windows
open ConcreteF.JointWindow (UnitVector Across Valid)
open ConcreteF.TriEnergy.Residual.FixedField (sites sites_mono)
noncomputable section
namespace ConcreteF.LinearChild
set_option maxHeartbeats 1200000
set_option maxRecDepth 4300
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
open ConcreteF.Windows
variable (K : ExplicitCurve.Size)
variable {T : Table Ground} {m : Posn Ground} {p u b : ℕ} {η : ℝ}
    {h l : RatFunc Ground}

theorem on_pair_tail (core : ChartCore T) (hm : small omegaK actionDepth m)
    (j : ℕ) (big : primeP ≤ p) (le : p ≤ u) (later : u ≤ b)
    (el : loss b ≤ η) (one : η ≤ 1)
    (lin : isSection h) (short : h ∈ opSet omegaK u)
    (lin' : isSection l) (short' : l ∈ opSet omegaK u)
    (room : rise K (j+270) b ≤ actionDepth) :
    ∃ s, b ≤ s ∧ rise K j s ≤ rise K (j+270) b ∧ ∃ f : T.Point → ℝ, UnitVector T f ∧
      Across T f (Row.motion (h + (m l-m 0))) (sites s) (loss s) (rise K j s) (2*η) ∧
      mass T.wt (fun i => shared T p m i ∧ f (row T T.core i) < dualLevel u) ≤ 3*loss u := by
  have hi := big.trans le
  have ht := hi.trans ((jump 110).grows u)
  have ub := ((jump 110).mono later).trans (jump_order (by decide : 110 ≤ 112) _)
  have bt := (jump 112).grows b
  let t := jump 112 b
  have tg : primeP ≤ t := ht.trans ub
  have ok : Valid (loss u) (pairLevel u) η :=
    ⟨pos hi,top hi,pos ht,top ht,(pos (hi.trans later)).trans_le el,one⟩
  have et := (WordEst.inv_mono (Regular.p100 (hi.trans later)) bt).trans el
  obtain ⟨pr,num⟩ := params tg ok
    (WordEst.inv_mono (Regular.p100 hi) (later.trans bt))
    (WordEst.inv_mono (Regular.p100 ht) ub) et
  have dep : rise K (j+140+120) (E t) ≤ rise K (j+270) b :=
    ((rise K _).mono (Price.budget (show t ≤ jump 112 b from le_rfl))).trans
      (rise_after K (by omega) (by omega))
  obtain ⟨r,ar,kr,f,hf,df,cf⟩ := translation_tail K core.core (j+140) big le
    ((later.trans bt).trans (E.grows t)) le_rfl le_rfl (top (tg.trans (E.grows _)))
    lin short (dep.trans room)
  have next : rise K (j+10+120) r ≤ rise K (j+140) r := rise_order K (by omega) _
  have er := (E.grows t).trans ar
  have high := tg.trans er
  have low := WordEst.inv_mono (Regular.p100 (tg.trans (E.grows _))) ar
  obtain ⟨s,rs,ks,g,hg,dg,cg⟩ := on_frame_tail K core hm (j+10) big le
    ((later.trans bt).trans er) le_rfl low (top (tg.trans (E.grows _)))
    lin' short' (next.trans (kr.trans (dep.trans room)))
  have k := ks.trans next
  have price : rise K j (E (E s)) ≤ rise K (j+10) s :=
    ((rise K j).mono (Price.budget (E_le_jump 0 s))).trans (rise_after K (by omega) (by omega))
  refine ⟨E (E s),bt.trans (er.trans (rs.trans ((E.grows _).trans (E.grows _)))),
    price.trans (k.trans (kr.trans dep)),?_⟩
  exact add_pair_tail K hi (ub.trans (er.trans rs)) (num.trans (ar.trans rs))
    ((pos (hi.trans later)).trans_le el) one hf hg
    (df.weaken (sites_mono rs) (WordEst.inv_mono (Regular.p100 high) rs) k pr)
    (dg.weaken (Finset.Subset.refl _) le_rfl le_rfl pr) cf cg


#print axioms on_pair_tail
end ConcreteF.LinearChild
