import TagTwoSquares

/-! A linear direction in the original chart, localized by its two squares. -/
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
variable {T : Table Ground} {s w r p u b j : ℕ} {x y z : Pt Ground}
  {f : ↥(sites s) → T.Point → ℝ} {η : ℝ}

def directionLevel (u : ℕ) := loss (jump 127 u)

theorem direction_lower (big : primeP ≤ u) :
    directionLevel u ≤ Signed.beta (squareOut u) (loss u) := by
  obtain ⟨_,_,top',lower,_⟩ := square_lower big
  have high := big.trans ((jump 125).grows u)
  have lo := WordEst.inv_mono (p100 big) ((jump 125).grows u)
  have p : (0:ℝ) < meetCost u := Nat.cast_pos.mpr (primeP_prime.pos.trans_le high)
  have e := Signed.level_lower (million high) lower lo
  have q : (meetCost u)^6 ≤ jump 127 u :=
    (Row.Sc.pow_le_P (p100 high) (by decide)).trans ((P_le_jump 0 _).trans (jump_comp (by decide) (by decide)))
  have d : directionLevel u ≤ Signed.level (squareOut u) (loss u) :=
    (inv_anti₀ (pow_pos p _) (by exact_mod_cast q)).trans e
  unfold Signed.level at d
  exact d.trans (by linarith only [d,show 0 < directionLevel u from pos (big.trans ((jump 127).grows u))])

theorem direction (j : ℕ) (core : ChartCore T) (big : primeP ≤ p) (le : p ≤ u)
    (later : u ≤ b) (high : primeP ≤ s) (low : E s ≤ w) (start : rowCost b ≤ w)
    (room : jump (j+580) w ≤ actionDepth) (target : loss b ≤ η)
    (h : Good x y z) (hx : Bdd omegaK p x) (hy : Bdd omegaK p y) (hz : Bdd omegaK p z)
    (a c : Ground) (ha : C a ∈ opSet omegaK (p+4)) (hc : C c ∈ opSet omegaK (p+4))
    (inp : Family T f (centered s w (jump (j+580) w)) (8*loss (rowCost b)))
    (old : mass T.wt (emptyAt T (childAt T p) f (rowLevel u)) ≤ 7*loss u) :
    ∃ d, w ≤ d ∧ jump j d ≤ jump (j+580) w ∧ ∃ g : ↥(sites s) → T.Point → ℝ,
      placed T (difference a c) s (jump j d) d (2*η) g ∧
      Family T g (Positive.singles Signed.moveConst (sites s) (jump j d) d) η ∧
      mass T.wt (emptyAt T (insidePair T p (gT h)) g (directionLevel u)) ≤ 24*loss u := by
  obtain ⟨r,wr,cap,⟨f1,h1,c1⟩,⟨f2,h2,c2⟩⟩ := two_squares j core big le later high low start room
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
  have bd := m.trans (((jump (j+580)).grows _).trans room)
  have inc : meetCost u ≤ meetCost b := (jump 125).mono later
  have paid := (WordEst.inv_mono (p100 (hu.trans ((jump 125).grows _))) inc).trans rate
  have final := (WordEst.inv_mono (p100 hi) ((jump 125).grows b)).trans target
  obtain ⟨g,mov,cn,losses⟩ := indexed_difference j core.core seed early (price.trans inc) bd le_rfl
    upper (WordEst.inv_mono (p100 hu) xl) (top hu) tr sr paid final h1 h2
    (fun _ q => q.1.2) c1 c2
  have dep : jump j (E (E r)) ≤ jump (j+6) r :=
    ((jump j).mono (Price.budget (E_le_jump 0 r))).trans (jump_comp (by omega) (by omega))
  refine ⟨E (E r),width.trans ((E.grows _).trans (E.grows _)),dep.trans cap,g,mov,cn,?_⟩
  refine (mass_mono T.wt_nn ?_).trans (losses.trans_eq (by unfold loss; ring))
  exact fun _ i => ⟨i.1,fun ⟨v,hv⟩ => i.2 ⟨v,(direction_lower hu).trans hv⟩⟩

#print axioms direction
end ConcreteF.Windows.Regular
