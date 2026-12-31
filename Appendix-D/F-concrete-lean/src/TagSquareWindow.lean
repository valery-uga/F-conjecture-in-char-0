import TagSquareRates

/-! One square family on the intersection of a horizontal parent and
a regular child certificate. -/
open scoped Classical
open ConcreteF.Final ConcreteF.Physical ConcreteF.TriEnergy ConcreteF.Motions
open ConcreteF.TriEnergy.Residual.FixedField (sites frameSize starRate)
open ConcreteF.TriEnergy.Positive (Family)
open ConcreteF.TriEnergy.Signed (atCore)
open ConcreteF.LinearChild (loss pos top shared)
open ConcreteF.SecondChart (Good Bdd gT)
open ExplicitCurve (E P H)
open RatFunc (C)
noncomputable section
namespace ConcreteF.Windows.Regular
set_option maxHeartbeats 1200000
set_option maxRecDepth 4700
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {T : Table Ground} {s w r n p u b j : ℕ} {x y z : Pt Ground}
  {f : ↥(sites s) → T.Point → ℝ} {m : Posn Ground}

def insidePair (T : Table Ground) (p : ℕ) (m : Posn Ground) (i : T.Active) :=
  childAt T p i ∧ shared T p m i

theorem centered_narrow {d : ℕ} (pos : 0 < w) (dep : d ≤ n) (v : ↥(sites s)) :
    centered s w d v ⊆ centered s w n v :=
  Finset.union_subset_union (Finset.union_subset_union
    (Signed.add_mono _ _ dep pos le_rfl) (Signed.add_mono _ _ dep pos le_rfl))
    (Signed.extMul_mono dep)

theorem one_square (j : ℕ) (core : ChartCore T) (big : primeP ≤ p) (le : p ≤ u)
    (later : u ≤ b) (high : primeP ≤ s) (low : E s ≤ w) (start : rowCost b ≤ w)
    (beginAt : E w ≤ r) (room : jump (j+280) r ≤ actionDepth)
    (h : Good x y z) (hx : Bdd omegaK p x) (hy : Bdd omegaK p y) (hz : Bdd omegaK p z)
    (v : Ground) (hv : C v ∈ opSet omegaK (p+4))
    (inp : Family T f (centered s w (jump (j+280) r)) (8*loss (rowCost b)))
    (old : mass T.wt (emptyAt T (childAt T p) f (rowLevel u)) ≤ 7*loss u) :
    ∃ d, r ≤ d ∧ jump j d ≤ jump (j+280) r ∧ ∃ out : ↥(sites s) → T.Point → ℝ,
      Family T out (squareTests s d (jump j d) v) (2*loss (squareCost b)) ∧
      mass T.wt (emptyAt T (insidePair T p (gT h)) out (squareOut u)) ≤ 11*loss u := by
  have hu := big.trans le
  have hb := hu.trans later
  have hw := high.trans ((E.grows _).trans low)
  have wr := (E.grows w).trans beginAt
  have hr := hw.trans wr
  have p18 : p+18 ≤ jump 1 u := by
    have sz := p100 hu
    exact (show _ ≤ 4*u+40 by omega).trans ((RayStage.fit sz).trans (P_le_jump _ _))
  have ur : jump 1 u ≤ r := (jump_le (by decide : 1 ≤ 160) later).trans (start.trans wr)
  have uw := (jump_le (by decide : 1 ≤ 160) later).trans start
  have lim : jump (j+2+270) r ≤ jump (j+280) r := jump_order (by omega) _
  obtain ⟨a,ra,ka,g,hg,move,cov⟩ :=
    LinearChild.square_shift core (j+2) big p18 ur le_rfl (top hr) h hx hy hz v hv (lim.trans room)
  have wide := ka.trans lim
  have reach : H 0 (jump j) a + 2 ≤ jump (j+2) a :=
    (Nat.add_le_add (Support.higher (by omega : 0 ≤ j) a) (by decide : 2 ≤ 9)).trans
      (RayStage.prep (p100 (hr.trans ra)) (by omega))
  obtain ⟨pr,dr,_⟩ := square_pay hu later
  obtain ⟨lv,lo,hi,_,fr⟩ := square_lower hu
  have ac := start.trans (wr.trans ra)
  have cost := (jump_order (by decide : 130 ≤ 160) b).trans ac
  have fx := fr.trans ((jump_le (by decide : 125 ≤ 160) later).trans ac)
  have seed : u ≤ stage (squareSeed u) := ((jump 112).grows _).trans ((jump 3).grows _)
  have early : p+2 ≤ stage (squareSeed u) :=
    (by omega : p+2 ≤ jump 1 u).trans ((jump_order (by decide : 1 ≤ 112) u).trans ((jump 3).grows _))
  have pw : p+5 ≤ w := (by omega : p+5 ≤ jump 1 u).trans uw
  have paid := ((jump (j+2)).grows _).trans (wide.trans room)
  have nn := pos (hb.trans ((jump 160).grows b))
  have up := (WordEst.inv_mono (p100 (hb.trans ((jump 130).grows _))) cost)
  have err := (WordEst.inv_mono (p100 (hb.trans ((jump 160).grows _))) (start.trans wr)).trans dr
  obtain ⟨d,ad,kd,out,fam,miss⟩ := extend_square (jump j) core.core (hu.trans seed) early
    fx paid high low (beginAt.trans ra) le_rfl hi (WordEst.inv_mono (p100 hu) seed) (top hu) up
    hv big pw (by positivity) pr
    (Positive.Family.relax T inp (by positivity) le_rfl (centered_narrow
      (primeP_prime.pos.trans_le hw) (reach.trans wide))) hg
    (move.weaken (Finset.Subset.refl _) le_rfl ((Nat.le_add_right _ 2).trans reach)
      (mul_le_mul_of_nonneg_left err (by norm_num)))
  refine ⟨d,ra.trans ad,kd.trans ((Nat.le_add_right _ 2).trans (reach.trans wide)),out,fam,?_⟩
  have smaller : loss (jump 1 u) ≤ loss u := WordEst.inv_mono (p100 hu) ((jump 1).grows _)
  refine (mass_mono T.wt_nn ?_).trans ((mass_or T.wt_nn old
    (mass_or T.wt_nn cov miss.le)).trans (by unfold loss at smaller ⊢; linarith only [smaller]))
  rintro i ⟨⟨on,sh⟩,fail⟩
  by_cases hit : ∃ k, rowLevel u ≤ atCore T (f k) i
  · obtain ⟨k,hk⟩ := hit
    rcases lt_or_ge (atCore T g i) (LinearChild.dualLevel (jump 1 u)) with bad|good
    · exact .inr (.inl ⟨sh,bad⟩)
    exact .inr (.inr ⟨on.2,⟨k,lo.trans hk⟩,lv.trans good,fail⟩)
  exact .inl ⟨on,hit⟩

#print axioms one_square
end ConcreteF.Windows.Regular
