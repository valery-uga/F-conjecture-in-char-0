import TagPairData

/-! The two rows and the auxiliary direction at one common width. -/
open scoped Classical
open RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.Physical ConcreteF.TriEnergy ConcreteF.Motions
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.TriEnergy.Positive (Family singles)
open ConcreteF.TriEnergy.Signed (atCore moveConst)
open ConcreteF.LinearChild (loss pos top)
open ConcreteF.SecondChart (Good Bdd sec gT pole)
open ConcreteF.Pencil (frame)
open RatFunc (C)
open ExplicitCurve (E P)
noncomputable section
namespace ConcreteF.Windows.Regular
set_option maxHeartbeats 1200000
set_option maxRecDepth 4700
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {T : Table Ground} {p u b j n : ℕ} {x y z : Pt Ground}

theorem side_squares (h : Good x y z) (hy : Bdd omegaK n y) (hz : Bdd omegaK n z)
    (np : n+7 ≤ p) :
    ∃ a c : Ground, C a ∈ opSet omegaK (p+4) ∧ C c ∈ opSet omegaK (p+4) ∧
      difference a c = sec z - sec y := by
  have eq : lin (z.1-y.1) (z.2-y.2) = sec z-sec y := by
    simp only [lin,sec,map_sub]
    ring
  obtain ⟨a,c,ma,mc,ok⟩ := difference_of_linear (n:=n+3) (sub_ne_zero.mpr h.zy)
    (eq.symm ▸ SecondChart.side_mem hy hz)
  exact ⟨a,c,opSet_mono _ (by omega) ma,opSet_mono _ (by omega) mc,ok.trans eq⟩

theorem scalar_plan (core : ChartCore T) (j : ℕ) (big : primeP ≤ p) (le : p ≤ u)
    (later : u ≤ b) (np : n+7 ≤ p) (h : Good x y z)
    (hx : Bdd omegaK n x) (hy : Bdd omegaK n y) (hz : Bdd omegaK n z)
    (room : jump (j+850) b ≤ actionDepth) :
    ∃ r, rowCost b ≤ r ∧ jump (j+5) r ≤ jump (j+850) b ∧
      Nonempty (MatchData T (bothAt T p (gT h)) h u b r j) := by
  have high := big.trans le
  have hi := high.trans later
  have bc := (jump 160).grows b
  have b0 := (jump 150).grows b
  have b1 : rowCost b ≤ rowCost (inputBudget b) := (jump 160).mono b0
  have price : jump (j+800+40) (rowCost (inputBudget b)) ≤ jump (j+850) b :=
    ((jump _).mono (jump_comp (by decide : 160 < 161) (by decide : 150 < 161))).trans
      (jump_comp (by omega) (by omega))
  obtain ⟨a⟩ := row_local (j+800) core.core big le (later.trans (bc.trans b1))
    le_rfl (top high) le_rfl (price.trans room)
  have low0 : rowCost (inputBudget b) ≤ a.r := ((jump 20).grows _).trans a.start
  have low := b1.trans low0
  have aw : primeP ≤ a.r := hi.trans (bc.trans low)
  have cap := a.cap.trans price
  have inc : n ≤ p := by omega
  obtain ⟨v,t,mv,mt,eq⟩ := side_squares h hy hz np
  have pay := (jump_order (by omega : j+220+580 ≤ j+800+8) a.r).trans cap
  have fit : jump (j+220+580) a.r ≤ actionDepth := pay.trans room
  obtain ⟨d,ad,kd,f,df,cf,cover⟩ := direction (j+220) core big le (later.trans b0) a.big a.low low0 fit
    le_rfl h (hx.mono inc) (hy.mono inc) (hz.mono inc) v t mv mt a.family a.cover
  rw [eq] at df
  have later' := kd.trans pay
  have bd := bc.trans (low.trans ad)
  have sm := (SecondChart.small_gT h hx hy hz).mono
    (((by omega : n+5 ≤ p).trans le).trans (later.trans (((jump (j+850)).grows _).trans room)))
  have endAt : jump (j+10+40) d ≤ jump (j+220) d := jump_order (by omega) _
  obtain ⟨c⟩ := row_local (j+10) (core.frame _ sm) big le (later.trans bd)
    le_rfl (top high) (WordEst.inv_mono (p100 (hi.trans bc)) (low.trans ad)) (endAt.trans (later'.trans room))
  have dc : d ≤ c.r := ((jump 20).grows _).trans c.start
  have cr := E.grows c.r
  have ar := ad.trans dc
  have rr := (p100 aw).trans ar
  have hp : p+5 ≤ a.r := ((by omega : p+5 ≤ p+9).trans
    ((SecondChart.plus_nine (p100 big)).trans (P_le_jump 160 p))).trans
      (((jump 160).mono (le.trans later)).trans low)
  have grow : jump (j+5) (E c.r) + 2 ≤ jump (j+10) c.r := by
    have q : jump (j+5) (E c.r) ≤ jump (j+7) c.r :=
      ((jump _).mono (E_le_jump 0 _)).trans (jump_comp (by omega) (by omega))
    exact (Nat.add_le_add q (by decide : 2 ≤ 9)).trans (RayStage.prep rr (by omega))
  have depth := grow.trans ((jump_order (by omega : j+10 ≤ j+10+8) _).trans (c.cap.trans endAt))
  have dep : E (E (E c.r)) ≤ jump (j+220) d :=
    (Price.budget (Price.budget (E_le_jump 0 _))).trans
      ((jump_order (by omega : 0+1+1 ≤ j+10+8) _).trans (c.cap.trans endAt))
  have weak := Positive.Family.relax T a.family
    (mul_nonneg (by norm_num) (pos (hi.trans (bc.trans b1))).le)
    (mul_le_mul_of_nonneg_left (WordEst.inv_mono (p100 (hi.trans bc)) b1) (by norm_num : (0:ℝ) ≤ 8))
    (fun _ => Finset.Subset.refl _)
  obtain ⟨parents⟩ := row_slice big le later a.big a.low hp (E.mono ar) (depth.trans kd) weak a.cover
  obtain ⟨children⟩ := row_slice big le later c.big c.low (hp.trans ar) le_rfl grow c.family c.cover
  exact ⟨E c.r,low.trans (ar.trans cr),(Nat.le_add_right _ 2).trans (depth.trans later'),
    pair_data h (hx.mono inc) (hy.mono inc) (hz.mono inc) big le later parents children a.big
      (((E.grows _).trans a.low).trans ad) (dc.trans cr) dep df cf cover⟩

#print axioms scalar_plan
end ConcreteF.Windows.Regular
