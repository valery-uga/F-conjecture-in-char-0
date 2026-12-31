import ColorNet
open scoped Classical NumberField
open NumberField RationalSections RationalSections.Localization RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.Physical ConcreteF.TriEnergy ConcreteF.Motions ConcreteF.SecondChart ConcreteF.CRT
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.TriEnergy.Positive (pad_in)
open ConcreteF.TriEnergy.Signed (atCore)
open ConcreteF.Windows.Regular (Tags highLevel initialRate)
open ConcreteF.LinearChild (loss pos)
open ExplicitCurve (E P)
noncomputable section
namespace ConcreteF.Windows
set_option maxHeartbeats 1050000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

/-- Uniform control for perturbations of labels carrying a nonzero color. -/
structure ActiveControl (T : Table Ground) (p r i j : ℕ) {V : Type} [Fintype V]
    (π : V → PrimeOf Ground) (A : V → T.Active → Prop) where
  atTime : ℕ
  low : r ≤ atTime
  high : atTime ≤ jump i r
  d : V → ℕ
  bound : ∀ v, 0 < d v ∧ d v ≤ atTime
  error : V → ℝ
  sum : ∑ v, error v ≤ loss p
  move : ∀ v (b : Pt Ground → Pt Ground),
    (∀ z ∈ points p, Bdd omegaK (jump j atTime) (b z)) →
    (∀ z ∈ points p, closePt (π v) (d v) (b z) z) →
    mass T.wt (fun a => A v a ∧ ∃ z ∈ points p, T.colors a (sec z) ≠ 0 ∧
      T.colors a (sec (b z)) ≠ T.colors a (sec z)) ≤ error v

variable {T : Table Ground} {p r i j : ℕ} {V : Type} [Fintype V]
  {π : V → PrimeOf Ground} {A : V → T.Active → Prop}

def ActiveControl.anchor (a : ActiveControl T p r i j π A) (big : primeP ≤ p) :
    AnchorOutput T p r i j π A := by
  refine ⟨a.atTime,a.low,a.high,a.d,a.bound,?_⟩
  intro b hb hc
  have bound : loss p ≤ allowance := (Price.loss big).trans (by norm_num [tol,allowance])
  refine le_trans (Finset.sum_le_sum fun v _ => ?_) (a.sum.trans bound)
  refine le_trans (mass_mono T.wt_nn ?_) (a.move v (b v) (hb v) (hc v))
  rintro u ⟨ha,cert,k,z,hz,eq,ne⟩
  refine ⟨ha,z,hz,?_,ne⟩
  rw [eq,cert.chosen.color k]
  exact Fin.succ_ne_zero _

#print axioms ActiveControl.anchor
end ConcreteF.Windows
