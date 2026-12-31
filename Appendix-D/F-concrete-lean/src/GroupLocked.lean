import GroupAssemble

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
def MatchDataTail.assigned {h : Good x y z} (a : MatchDataTail K T B h u b r j)
    (v : ↥(sites r)) (i : T.Active) := B i ∧ directionLevel u ≤ atCore T (a.f v) i

theorem MatchDataTail.locked {h : Good x y z} (a : MatchDataTail K T B h u b r j)
    (core : Core T) (big : primeP ≤ p) (le : p ≤ u) (later : u ≤ b)
    (low : rowCost b ≤ r) (room : r ≤ actionDepth) (he : loss b ≤ η)
    (hy : Bdd omegaK p y) (hz : Bdd omegaK p z) (sub : ∀ i, B i → Cert (plane p) (T.colors i)) :
    ∃ v : ↥(sites r) → T.Point → ℝ,
      Family T v (fun i => scalarsAt (dilation (sec y)) r (E (E r)) (rise K j (E (E r))) i ∪
        scalarsAt (parentRow y z) r (E (E r)) (rise K j (E (E r))) i) (2*η) ∧
      Tracks T (a.assigned K) v (scalarLevel u) (34*loss u) := by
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
  have track : Tracks T (a.assigned K) a.g (directionLevel u) (33*loss u) := by
    have total := mass_or T.wt_nn (mass_or T.wt_nn a.cg a.cw) (mass_or T.wt_nn c1 c2)
    refine (mass_mono T.wt_nn ?_).trans (total.trans_eq (by ring))
    rintro i ⟨v,⟨on,hit⟩,miss⟩
    by_cases g : ∃ l, directionLevel u ≤ atCore T (a.g l) i
    · by_cases w : ∃ l, directionLevel u ≤ atCore T (a.w l) i
      · obtain ⟨k,hk⟩ := g
        obtain ⟨l,hl⟩ := w
        by_cases eq : v = l
        · subst l
          exact Or.inr (Or.inr ⟨sub i on,v,k,fun e => miss.not_ge (e.symm ▸ hk),
            drop.trans hl,drop.trans hk⟩)
        exact Or.inr (Or.inl ⟨sub i on,v,l,eq,drop.trans hit,drop.trans hl⟩)
      exact Or.inl (Or.inr ⟨on,w⟩)
    exact Or.inl (Or.inl ⟨on,g⟩)
  have first : Tracks T (a.assigned K) a.f (directionLevel u) 0 := by
    have no (i) : ¬ ∃ v, a.assigned K v i ∧ atCore T (a.f v) i < directionLevel u :=
      fun ⟨_,h,l⟩ => l.not_ge h.2
    simp only [Tracks,mass,flag_false (no _),mul_zero,Finset.sum_const_zero,le_refl]
  have step : jump 127 u ≤ commonBudget b := jump_le (by decide) later
  have next := WordEst.inv_mono (p100 high) step
  obtain ⟨v,fam,cov⟩ := join_rows_tail K h j (high.trans step) tr next up (next.trans small) (top hi)
    ((WordEst.inv_mono (p100 (hi.trans later)) ((jump 140).grows b)).trans he) a.parent a.child
  exact ⟨v,fam,(first.join track cov).weaken (fun _ _ h => h) sl (by linarith only [pos hi])⟩

#print axioms MatchDataTail.locked
end ConcreteF.Windows.Regular
