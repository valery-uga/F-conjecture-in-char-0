import ObliqueBlend

/-!
# A single prescribed line with a threshold independent of the labels

The reciprocal coverage loss is bounded by t. Even when the coordinates
of the six points are chosen much later, the threshold is at least
1/E(t). Only the arithmetic budget uses the larger input u.
-/
open scoped Classical
open ExplicitCurve (E P H)
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.Pencil ConcreteF.Motions
open ConcreteF.CRT ConcreteF.Windows ConcreteF.Windows.Regular
open ConcreteF.JointWindow (UnitVector Near)
open ConcreteF.TriEnergy.Residual.FixedField
open ConcreteF.SecondChart (Bdd Pick)
noncomputable section
namespace ConcreteF.Oblique
set_option maxHeartbeats 1200000
set_option maxRecDepth 4400
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

variable {u t : ℕ} {α η : ℝ} {T : Table Ground} {R : Nine} {L : Pt Ground}

theorem threshold (big : primeP ≤ t) (la : (t:ℝ)⁻¹ ≤ α) (ha : α ≤ 1) :
    (E t:ℝ)⁻¹ ≤ outcome α/2 := by
  have l := huge big
  have a := (Rate.small big la).grow (by decide : 0 ≤ 3)
  have v := appropriate a.pos ha zero_lt_one le_rfl
  have b := beta_rate big a
  have g := first_rate big a
  have e := level_cost big b g v
  have f := level_cost big b e (valid2 v)
  have m := Within.start (primeP_prime.two_le.trans big) ((by decide : M ≤ 10^9).trans l)
  have last := (f.divide m (by decide)).by_num (n:=2) 2 (by norm_num) (by decide) (by omega)
  exact last.lower (by omega)

theorem params (big : primeP ≤ u) (la : (u:ℝ)⁻¹ ≤ α) (ha : α ≤ 1)
    (le : (u:ℝ)⁻¹ ≤ η) (he : η ≤ 1) :
    Range u (E u) α η ∧ firstSteps α η ≤ E u ∧ nextSteps α η ≤ E u := by
  have h := Regular.full_payment big le_rfl la ha
    ((Rate.small big le).grow (by decide : 0 ≤ 1)) he
  have a := (Rate.small big la).grow (by decide : 0 ≤ 3)
  have b := (Rate.small big le).grow (by decide : 0 ≤ 1)
  obtain ⟨f,g,tol⟩ := working big a ha b he
  have q := h.range
  exact ⟨⟨q.big,q.degree,q.coeff,q.flat,q.input,a.pos,ha,b.pos,he,tol⟩,f,g⟩

theorem common_price (u : ℕ) :
    H 6 (jump 20) (E u) ≤ jump 28 u :=
  (Regular.later 20 _).trans ((((jump _).mono (E_le_jump 0 u)).trans
    (jump_comp (by decide) (by decide))))

theorem fixed_line (big : primeP ≤ t) (early : t ≤ u)
    (la : (t:ℝ)⁻¹ ≤ α) (ha : α ≤ 1) (le : (u:ℝ)⁻¹ ≤ η) (he : η ≤ 1)
    (coord : ∀ i, Bdd omegaK u (R i)) (short : Bdd omegaK (u+4) L)
    (test : T.tests omegaK (jump 28 u)) (expanded : (T.expand omegaK (jump 28 u)).card ≤ 2*T.core.card) :
    ∃ y, u ≤ y ∧ jump 20 y ≤ jump 28 u ∧ ∃ g : T.Point → ℝ, UnitVector T g ∧
      Near T g (rowOp L.2 L.1) (sites y) (y:ℝ)⁻¹ (jump 20 y) η ∧
      mass T.wt (fun i => FixedPencil.formed T L R i ∧ g (row T T.core i) < (E t:ℝ)⁻¹) ≤ α := by
  have high := big.trans early
  obtain ⟨h,l1,l2⟩ := params high ((WordEst.inv_mono (p100 big) early).trans la) ha le he
  have a := h.input
  have many : Fintype.card Pick ≤ ExplicitCurve.count (E u) :=
    SecondChart.pick_count.trans_le ((by have := p100 high; omega : 27 ≤ u).trans
      ((E.grows _).trans ((Nat.le_succ _).trans (ExplicitCurve.count_ge _))))
  let K := jump 20
  have bound := (priced K h.big h.input).trans (common_price u)
  obtain ⟨c,ac,kc,w⟩ := common (X R) (Y R) (Z R)
    (H 4 K) h.big h.degree h.coeff h.flat (by omega) (fun _ => coord _) (fun _ => coord _)
    (fun _ => coord _) many (portion_pos h.ha) (portion_le h.ha1) (initial_pos h.valid)
    h.tol test expanded bound
  have dep : u+4+5 ≤ H 2 K (E c) := a.trans (ac.trans ((E.grows c).trans ((H 2 K).grows _)))
  have has := spend K (h.big.trans ac) (l1.trans ac) (l2.trans ac)
  obtain ⟨g,unit,near,miss⟩ := FixedPencil.one h coord short ac dep (fun i => restrict_depth (w i) has)
  have dx : H 4 (H 4 K) (E u) ≤ jump 28 u :=
    (Nat.le_add_right _ _).trans ((Nat.le_add_right _ 30).trans bound)
  have lo := (E.grows u).trans (ac.trans (E.grows _))
  have pr := (cost_ge _ _ _).trans (has.trans (kc.trans dx))
  have kd := ExplicitCurve.pays_call (H 2) K (E c)
  refine ⟨E c,lo,kd.trans pr,g,unit,near.weaken (sites_mono (E.grows _))
    (width_paid h.degree (a.trans ac) (l1.trans ac) (l2.trans ac)) kd le_rfl,?_⟩
  exact (mass_mono T.wt_nn (fun _ e => ⟨e.1,e.2.trans_le (threshold big la ha)⟩)).trans miss

#print axioms fixed_line
end ConcreteF.Oblique
