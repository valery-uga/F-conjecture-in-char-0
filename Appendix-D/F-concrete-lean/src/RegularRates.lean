import RegularPrice

/-!
# All numerical inputs for a pencil and a subsequent signed selection

The early integer t dominates the inverse requested loss and the
coefficient depth u. A bound on the total number of certificate choices
controls the level at which the additive witness reaches that event.
-/
open scoped Classical
open ExplicitCurve (E P count)
open ConcreteF.CRT ConcreteF.TriEnergy.Residual.FixedField
open ConcreteF.JointWindow (Valid)
open ConcreteF.Pencil (M total portion charge firstLevel price drift firstSteps nextSteps)
noncomputable section
namespace ConcreteF.Windows.Regular

set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {u t : ℕ} {α η : ℝ}

theorem total_bound (big : primeP ≤ u) (lo : u ≤ t) : Within t 2 (total u) := by
  have m := p100 big
  have h : (points u).card ≤ P u := by
    have b := Third.image_count m (1 : Posn Ground)
    rw [Finset.card_image_of_injective _ (Equiv.injective _)] at b
    unfold plane at b
    rwa [Finset.card_image_of_injective _ Two.sec_injective] at b
  have f : total u = (points u).card^9 := by
    simp only [total,Pencil.Code,Fintype.card_fun,Fintype.card_prod,
      Fintype.card_fin,Fintype.card_coe]
  have b : 2 ≤ t := primeP_prime.two_le.trans (big.trans lo)
  rw [f]
  exact ⟨b,(Nat.pow_le_pow_left (h.trans (P.mono lo)) 9).trans
    (Row.Sc.pow_le_P ((m.trans lo).trans (P.grows _)) (by decide))⟩

theorem total_work (big : primeP ≤ u) (lo : u ≤ t) : total u*27 ≤ count (E t) := by
  have m := (p100 big).trans lo
  have h := total_bound big lo
  exact ((h.mul (Within.start h.base (by omega : 27 ≤ t))).pay (by omega)).trans
    ((Nat.le_succ _).trans (ExplicitCurve.count_ge _))

theorem price_input (big : primeP ≤ u) (lo : u ≤ t)
    (la : (t:ℝ)⁻¹ ≤ α) : Rate t 3 (price u α) :=
  (Rate.small (big.trans lo) la).divide (total_bound big lo) (Pencil.total_ne _)

theorem price_one (big : primeP ≤ u) (lo : u ≤ t) (la : (t:ℝ)⁻¹ ≤ α)
    (ha : α ≤ 1) : price u α ≤ 1 := by
  have pos := (Rate.small (big.trans lo) la).pos
  exact (div_le_self pos.le (by exact_mod_cast Pencil.total_ne u)).trans ha

theorem portion_rate (p : primeP ≤ t) (a : Rate t 3 α) : Rate t 4 (portion α) :=
  a.by_num (n:=54) _ (by norm_num) (by decide) ((by decide : 54 ≤ 100).trans (p100 p))

theorem beta_rate (p : primeP ≤ t) (a : Rate t 3 α) : Rate t 4 (charge α) := by
  have m := huge p
  exact a.by_num (n:=4*81^3) _ (by norm_num [M]) (by decide)
    ((by decide : 4*81^3 ≤ 10^9).trans m)

theorem first_rate (p : primeP ≤ t) (a : Rate t 3 α) : Rate t 7 (firstLevel α) := by
  have l := huge p
  have c := (portion_rate p a).pow (show 3 ≤ t by omega)
  have f := c.by_num (n:=2^16) (2^16) (by norm_num) (by decide) (by omega)
  exact f.by_num (n:=4) _ (by norm_num) (by decide) (by omega)

theorem threshold_rate (big : primeP ≤ u) (lo : u ≤ t) (la : (t:ℝ)⁻¹ ≤ α)
    (ha : α ≤ 1) : (E t:ℝ)⁻¹ ≤ Pencil.threshold u α := by
  have l := (huge big).trans lo
  have p := big.trans lo
  have price := price_input big lo la
  have valid := Pencil.appropriate price.pos (price_one big lo la ha) zero_lt_one le_rfl
  have b := beta_rate p price
  have c := first_rate p price
  have f := level_cost p b c valid
  have g := level_cost p b f (Pencil.valid2 valid)
  have ti := total_bound big lo
  have m := Within.start ti.base ((by decide : M ≤ 10^9).trans l)
  have last := (g.divide m (by decide)).divide ti (Pencil.total_ne u)
  exact last.lower (by omega)

theorem working (high : primeP ≤ t) (a : Rate t 3 α) (ha : α ≤ 1)
    (b : Rate t 1 η) (he : η ≤ 1) :
    firstSteps α η ≤ E t ∧ nextSteps α η ≤ E t ∧
      (driftRate (portion α) (drift α η))⁻¹ ≤ (E t:ℝ) := by
  have l := huge high
  have valid := Pencil.appropriate a.pos ha b.pos he
  have s := beta_rate high a
  have g := first_rate high a
  have g1 := level_cost high s g valid
  have k := b.by_num (n:=3) 3 (by norm_num) (by decide) (by omega)
  have n := rate_cost high s g1 k (Pencil.valid2 valid)
  have m := rate_cost high s g n (Pencil.valid1 valid)
  have one := Within.start (by omega : 2 ≤ t) (by omega : 1 ≤ t)
  refine ⟨(m.ceil.add one).pay (by apply Nat.le_trans _ l; decide), (n.ceil.add one).pay (by apply Nat.le_trans _ l; decide),?_⟩
  have c := (portion_rate high a).pow (show 3 ≤ t by omega)
  have f := c.by_num (n:=2^16) (2^16) (by norm_num) (by decide) (by omega)
  have d := f.by_num (n:=1024) 1024 (by norm_num) (by decide) (by omega)
  have e := m.by_num (n:=4) 4 (by norm_num) (by decide) (by omega)
  exact (d.minimum e).pay (by apply Nat.le_trans _ l; decide)

theorem full_payment (big : primeP ≤ u) (lo : u ≤ t) (la : (t:ℝ)⁻¹ ≤ α)
    (ha : α ≤ 1) (b : Rate t 1 η) (he : η ≤ 1) :
    Pencil.Paid u (E t) α η := by
  have high := big.trans lo
  have l := p100 high
  have p := price_input big lo la
  have q := price_one big lo la ha
  obtain ⟨m,n,tol⟩ := working high p q b he
  have k := primeP_prime.two_le.trans high
  have step := (Within.start k lo).add (Within.start k (show 4 ≤ t by omega))
  have bound : scalarBound (u+4) ≤ E t :=
    (SecondChart.scalarBound_le_P (big.trans (Nat.le_add_right _ _))).trans
      (step.applyP.pay (by omega))
  have min := Budget.ground_le_E t
  have caps := (SecondChart.plus_nine l).trans min
  exact ⟨⟨high.trans (E.grows _),big.trans (Nat.le_add_right _ _),bound,
    (scalarWithin le_rfl high).pay (by omega), (Nat.add_le_add_right lo 9).trans caps,
    p.pos,q,b.pos,he,tol⟩,m,n,total_work big lo⟩

#print axioms threshold_rate
#print axioms working
#print axioms full_payment
end ConcreteF.Windows.Regular
