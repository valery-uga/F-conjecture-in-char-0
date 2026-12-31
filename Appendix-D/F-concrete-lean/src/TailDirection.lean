import TailTwoSquares

/-! Continuation version of TagDirection. Only the depth of subsequent requests depends on the tail. -/
open scoped Classical
open ConcreteF.Final ConcreteF.Physical ConcreteF.TriEnergy ConcreteF.Motions
open ConcreteF.TriEnergy.Residual.FixedField (sites million)
open ConcreteF.TriEnergy.Positive (Family)
open ConcreteF.LinearChild (loss pos top)
open ConcreteF.SecondChart (Good Bdd gT)
open ExplicitCurve (E P)
open RatFunc (C)
noncomputable section
namespace ConcreteF.Windows.Regular
set_option maxHeartbeats 1050000
set_option maxRecDepth 4900
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
open ConcreteF.Windows
variable (K : ExplicitCurve.Size)
variable {T : Table Ground} {s w r p u b j : ℕ} {x y z : Pt Ground}
  {f : ↥(sites s) → T.Point → ℝ} {η : ℝ}

theorem direction_tail (j : ℕ) (core : ChartCore T) (big : primeP ≤ p) (le : p ≤ u)
    (later : u ≤ b) (high : primeP ≤ s) (low : E s ≤ w) (start : rowCost b ≤ w)
    (room : rise K (j+580) w ≤ actionDepth) (target : loss b ≤ η)
    (h : Good x y z) (hx : Bdd omegaK p x) (hy : Bdd omegaK p y) (hz : Bdd omegaK p z)
    (a c : Ground) (ha : C a ∈ opSet omegaK (p+4)) (hc : C c ∈ opSet omegaK (p+4))
    (inp : Family T f (centered s w (rise K (j+580) w)) (8*loss (rowCost b)))
    (old : mass T.wt (emptyAt T (childAt T p) f (rowLevel u)) ≤ 7*loss u) :
    ∃ d, w ≤ d ∧ rise K j d ≤ rise K (j+580) w ∧ ∃ g : ↥(sites s) → T.Point → ℝ,
      placed T (difference a c) s (rise K j d) d (2*η) g ∧
      Family T g (Positive.singles Signed.moveConst (sites s) (rise K j d) d) η ∧
      mass T.wt (emptyAt T (insidePair T p (gT h)) g (directionLevel u)) ≤ 24*loss u := by
  obtain ⟨r,wr,cap,⟨f1,h1,c1⟩,⟨f2,h2,c2⟩⟩ := two_squares_tail K j core big le later high low start room
    h hx hy hz a c ha hc inp old
  have hu := big.trans le
  have hi := hu.trans later
  have xl := ((jump 112).grows u).trans ((jump 3).grows (squareSeed u))
  have seed := hu.trans xl
  have early : p+2 ≤ stage (squareSeed u) :=
    (Nat.add_le_add le (by decide : 2 ≤ 9)).trans
      ((SecondChart.plus_nine (p100 hu)).trans ((P_le_jump 112 _).trans ((jump 3).grows _)))
  obtain ⟨_,_,upper,rate,price⟩ := square_lower hu
  have m : meetCost b ≤ w := (jump_order (by decide : 125 ≤ 160) _).trans start
  have tr := (E.mono m).trans wr
  have width := (E.grows w).trans wr
  have sr := (E.grows s).trans (low.trans width)
  have bd := m.trans (((rise K (j+580)).grows _).trans room)
  have inc : meetCost u ≤ meetCost b := (jump 125).mono later
  have paid := (WordEst.inv_mono (p100 (hu.trans ((jump 125).grows _))) inc).trans rate
  have final := (WordEst.inv_mono (p100 hi) ((jump 125).grows b)).trans target
  obtain ⟨g,mov,cn,losses⟩ := indexed_difference_tail K j core.core seed early (price.trans inc) bd le_rfl
    upper (WordEst.inv_mono (p100 hu) xl) (top hu) tr sr paid final h1 h2
    (fun _ q => q.1.2) c1 c2
  have dep : rise K j (E (E r)) ≤ rise K (j+6) r :=
    ((rise K j).mono (Price.budget (E_le_jump 0 r))).trans (rise_after K (by omega) (by omega))
  refine ⟨E (E r),width.trans ((E.grows _).trans (E.grows _)),dep.trans cap,g,mov,cn,?_⟩
  refine (mass_mono T.wt_nn ?_).trans (losses.trans_eq (by unfold loss; ring))
  exact fun _ i => ⟨i.1,fun ⟨v,hv⟩ => i.2 ⟨v,(direction_lower hu).trans hv⟩⟩


#print axioms direction_tail
end ConcreteF.Windows.Regular
