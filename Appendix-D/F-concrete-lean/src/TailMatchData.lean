import TailMatchRows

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

structure MatchDataTail (T : Table Ground) (B : T.Active → Prop) (h : Good x y z)
    (u b r j : ℕ) where
  f : ↥(sites r) → T.Point → ℝ
  g : ↥(sites r) → T.Point → ℝ
  w : ↥(sites r) → T.Point → ℝ
  parent : Family T f (scalarsAt (parentRow y z) r r (rise K (j+5) r)) (fineDrift b)
  child : Family T g (scalarsAt (childRow h) r r (rise K (j+5) r)) (fineDrift b)
  fixed : Family T f (singles moveConst (sites r) (E (E r)) r) (fineDrift b)
  side : placed T (sec z-sec y) r (E (E r)) r (fineDrift b) g
  left : Family T w (singles moveConst (sites r) (E (E r)) r) (fineDrift b)
  right : placed T (sec z-sec y) r (E (E r)) r (fineDrift b) w
  cf : mass T.wt (emptyAt T B f (directionLevel u)) ≤ 7*loss u
  cg : mass T.wt (emptyAt T B g (directionLevel u)) ≤ 7*loss u
  cw : mass T.wt (emptyAt T B w (directionLevel u)) ≤ 24*loss u

theorem MatchDataTail.join {h : Good x y z} (a : MatchDataTail K T B h u b r j)
    (core : Core T) (big : primeP ≤ p) (le : p ≤ u) (later : u ≤ b)
    (low : rowCost b ≤ r) (room : r ≤ actionDepth) (he : loss b ≤ η)
    (hy : Bdd omegaK p y) (hz : Bdd omegaK p z) (sub : ∀ i, B i → Cert (plane p) (T.colors i)) :
    ∃ v : ↥(sites r) → T.Point → ℝ,
      Family T v (fun i => scalarsAt (dilation (sec y)) r (E (E r)) (rise K j (E (E r))) i ∪
        scalarsAt (parentRow y z) r (E (E r)) (rise K j (E (E r))) i) (2*η) ∧
      mass T.wt (emptyAt T B v (scalarLevel u)) ≤ 41*loss u := by
  have hi := big.trans le
  have high := hi.trans ((jump 127).grows u)
  have early : p+3 ≤ jump 127 u :=
    (Nat.add_le_add le (by decide : 3 ≤ 9)).trans
      ((SecondChart.plus_nine (p100 hi)).trans (P_le_jump _ _))
  have front : p+2 ≤ jump 127 u := by omega
  obtain ⟨fr,_,m⟩ := match_paid hi later
  have tr := m.trans low
  have bound := ((E.grows _).trans tr).trans room
  obtain ⟨_,up,sl,drop⟩ := match_level hi
  have small : directionLevel u ≤ loss u := WordEst.inv_mono (p100 hi) ((jump 127).grows u)
  have c1 := fine_conflict core high front fr bound le_rfl up small (top hi) tr le_rfl a.fixed a.left
  have l : isSection (sec z-sec y) := by
    refine ⟨z.1-y.1,z.2-y.2,?_⟩
    simp only [sec,lin,map_sub]
    ring
  have c2 := line_conflict core high front (sub_ne_zero.mpr h.sec_ne.2.2) l
    (opSet_mono _ early (SecondChart.side_mem hy hz)) fr bound le_rfl up small (top hi) tr
    le_rfl a.right a.side
  have yes := common_high sub a.cf a.cg a.cw drop c1 c2
  have step : jump 127 u ≤ commonBudget b := jump_le (by decide) later
  have next := WordEst.inv_mono (p100 high) step
  obtain ⟨v,fam,cov⟩ := scalar_result_tail K h j (high.trans step) tr next up (next.trans small) (top hi)
    ((WordEst.inv_mono (p100 (hi.trans later)) ((jump 140).grows b)).trans he) a.parent a.child yes
  exact ⟨v,fam,(mass_mono T.wt_nn (fun _ i => ⟨i.1,fun ⟨k,hk⟩ =>
    i.2 ⟨k,sl.trans hk⟩⟩)).trans cov⟩


#print axioms MatchDataTail.join
end ConcreteF.Windows.Regular
