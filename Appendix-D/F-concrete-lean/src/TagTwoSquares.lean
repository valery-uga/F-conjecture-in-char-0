import TagSquareWindow

/-! A common window for the square witnesses in both directions. -/
open scoped Classical
open ConcreteF.Final ConcreteF.Physical ConcreteF.TriEnergy ConcreteF.Motions
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.TriEnergy.Positive (Family)
open ConcreteF.LinearChild (loss pos top)
open ConcreteF.SecondChart (Good Bdd gT)
open ExplicitCurve (E P)
open RatFunc (C)
noncomputable section
namespace ConcreteF.Windows.Regular
set_option maxHeartbeats 1050000
set_option maxRecDepth 4700
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {T : Table Ground} {s w r n p u b j : ℕ} {x y z : Pt Ground}
  {f : ↥(sites s) → T.Point → ℝ}

def squareReady (T : Table Ground) (s p u b j r : ℕ) (m : Posn Ground) (a : Ground) :=
  ∃ out : ↥(sites s) → T.Point → ℝ,
    Family T out (squareTests s r (jump (j+6) r) a) (loss (E (meetCost b))) ∧
    mass T.wt (emptyAt T (insidePair T p m) out (squareOut u)) ≤ 11*loss u

theorem two_squares (j : ℕ) (core : ChartCore T) (big : primeP ≤ p) (le : p ≤ u)
    (later : u ≤ b) (high : primeP ≤ s) (low : E s ≤ w) (start : rowCost b ≤ w)
    (room : jump (j+580) w ≤ actionDepth)
    (h : Good x y z) (hx : Bdd omegaK p x) (hy : Bdd omegaK p y) (hz : Bdd omegaK p z)
    (a c : Ground) (ha : C a ∈ opSet omegaK (p+4)) (hc : C c ∈ opSet omegaK (p+4))
    (inp : Family T f (centered s w (jump (j+580) w)) (8*loss (rowCost b)))
    (old : mass T.wt (emptyAt T (childAt T p) f (rowLevel u)) ≤ 7*loss u) :
    ∃ r, E w ≤ r ∧ jump (j+6) r ≤ jump (j+580) w ∧
      squareReady T s p u b j r (gT h) a ∧ squareReady T s p u b j r (gT h) c := by
  have hi := big.trans (le.trans later)
  have nn := pos (hi.trans ((jump 160).grows b))
  have wp := primeP_prime.pos.trans_le (high.trans ((E.grows _).trans low))
  have pay : jump (j+290+280) (E w) ≤ jump (j+580) w :=
    ((jump _).mono (E_le_jump 0 w)).trans (jump_comp (by omega) (by omega))
  obtain ⟨v,uv,kv,f1,h1,b1⟩ := one_square (j+290) core big le later high low start
    le_rfl (pay.trans room) h hx hy hz a ha
    (Positive.Family.relax T inp (by positivity) le_rfl (centered_narrow wp pay)) old
  have lim := kv.trans pay
  have bound := (jump_order (by omega : j+6+280 ≤ j+290) v).trans lim
  obtain ⟨r,vr,kr,f2,h2,b2⟩ := one_square (j+6) core big le later high low start
    uv (bound.trans room) h hx hy hz c hc
    (Positive.Family.relax T inp (by positivity) le_rfl (centered_narrow wp bound)) old
  have cost := (square_pay (big.trans le) later).2.2
  have vp := wp.trans_le ((E.grows _).trans uv)
  have ep := pos (hi.trans ((jump 130).grows b))
  have narrow := kr.trans (jump_order (by omega : j+6+280 ≤ j+290) v)
  exact ⟨r,uv.trans vr,kr.trans bound,⟨f1,Positive.Family.relax T h1
    (mul_nonneg (by norm_num) ep.le) cost (fun _ => Finset.union_subset_union
      (Signed.add_mono _ _ narrow vp vr) (Signed.add_mono _ _ narrow vp vr)),b1⟩,
    f2,Positive.Family.relax T h2 (mul_nonneg (by norm_num) ep.le) cost
      (fun _ => Finset.Subset.refl _),b2⟩

#print axioms two_squares
end ConcreteF.Windows.Regular
