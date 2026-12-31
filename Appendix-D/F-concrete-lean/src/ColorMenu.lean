import ColorVertex
open scoped Classical NumberField
open NumberField RationalSections RationalSections.Localization RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.Physical ConcreteF.TriEnergy ConcreteF.Motions
open ConcreteF.SecondChart ConcreteF.CRT
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.TriEnergy.Positive (Family conflict pad_in)
open ConcreteF.TriEnergy.Signed (atCore)
open ConcreteF.LinearChild (loss pos top)
open ExplicitCurve (H E P Size)
noncomputable section
namespace ConcreteF.Windows.Colors
set_option maxHeartbeats 1000000
set_option maxRecDepth 4700
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
open Regular
open ConcreteF.LinearChild (Menu number)
variable {T : Table Ground} {p r j i k : ℕ} {V : Type} [Fintype V]
    {π : V → PrimeOf Ground} {A : V → T.Active → Prop}

structure Trials (T : Table Ground) (p r i j : ℕ) {V : Type} [Fintype V]
    (π : V → PrimeOf Ground) (A : V → T.Active → Prop) where
  atTime : ℕ
  low : r ≤ atTime
  high : atTime ≤ jump i r
  d : V → ℕ
  bound : ∀ v, 0 < d v ∧ d v ≤ atTime
  error : Menu p → V → ℝ
  sum : ∀ m, ∑ v, error m v ≤ loss (jump 10 p)
  move : ∀ m v (b : Pt Ground → Pt Ground),
    (∀ z ∈ points p, Bdd omegaK (jump j atTime) (b z)) →
    (∀ z ∈ points p, closePt (π v) (d v) (b z) z) →
    mass T.wt (lost T (A v) m b) ≤ error m v

theorem menu_cost (big : primeP ≤ p) :
    (Fintype.card (Menu p):ℝ) * loss (jump 10 p) ≤ loss p := by
  have hi := p100 big
  have hp := primeP_prime.pos.trans_le big
  have hq := hp.trans_le ((jump 10).grows p)
  have cap : P (P (P p)) ≤ jump 10 p :=
    (P_le_jump 2 _).trans (((jump 2).mono ((P_le_jump 0 _).trans
      (((jump 0).mono (P_le_jump 0 _)).trans (jump_twice _ _)))).trans
        (jump_comp (by decide) (by decide)))
  have le : Fintype.card (Menu p) * p ≤ jump 10 p := by
    have h := (P.grows p).trans (P.grows _)
    refine (Nat.mul_le_mul (number hi) h).trans ?_
    rw [← pow_two]
    exact (Row.Sc.pow_le_P (hi.trans h) (by decide : 2 ≤ 125)).trans cap
  unfold loss
  rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast le

def Trials.control (b : Trials T p r i j π A) (core : Core T)
    (a : ColorInput T p r k π A) : ActiveControl T p r i j π A := by
  refine ⟨b.atTime,b.low,b.high,b.d,b.bound,fun v => ∑ m, b.error m v,?_,?_⟩
  · rw [Finset.sum_comm]
    refine (Finset.sum_le_sum (fun m _ => b.sum m)).trans ?_
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact menu_cost a.big
  intro v g hg hc
  have cap := a.low.trans (((jump k).grows _).trans a.paid)
  have room := (SecondChart.plus_nine (p100 a.big)).trans ((P_le_jump 1000 _).trans cap)
  exact (union core room (a.regular v) g).trans
    (Finset.sum_le_sum fun m _ => b.move m v g hg hc)

def VertexEstimate (T : Table Ground) : Prop :=
  ∀ {V : Type} [Fintype V] {π : V → PrimeOf Ground} {A : V → T.Active → Prop}
    {p r k : ℕ}, ColorInput T p r k π A → ∀ i j : ℕ, j+1500 ≤ i → i+1000 ≤ k →
      Nonempty (Trials T p r i j π A)

theorem from_vertices (core : Core T) (vert : VertexEstimate T) : ActiveEstimate T := by
  intro V _ π A p r k a i j ji ik
  obtain ⟨b⟩ := vert a i j ji ik
  exact ⟨b.control core a⟩

#print axioms from_vertices
end ConcreteF.Windows.Colors
