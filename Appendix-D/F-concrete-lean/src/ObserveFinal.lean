import ObserveLoss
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
open ConcreteF.Windows.Observe ConcreteF.Windows.Observe.Horizontal


theorem Coverage.trials (c : Coverage T p r i j π A) (core : Core T)
    (a : ColorInput T p r k π A) : Nonempty (Trials T p r i j π A) := by
  have pr := ((jump 1000).grows _).trans a.low
  have pt := pr.trans (c.low.trans ((jump j).grows _))
  let P := fun v => Testable (π v) p c.time (jump j c.time)
  have uniform (m : Menu p) (b : V → Pt Ground → Pt Ground) (hb : ∀ v, P v (b v)) :
      ∑ v, mass T.wt (lost T (A v) m (b v)) ≤ loss (jump 10 p) := by
    by_cases g : LinearChild.good m
    · obtain ⟨z⟩ := c.all m g
      exact z.loss_bound core pt b hb
    have no (v u) : ¬lost T (A v) m (b v) u := fun h => g h.2.1.2.1
    simp only [mass,flag_false (no _ _),mul_zero,Finset.sum_const_zero]
    exact (pos (a.big.trans ((jump 10).grows _))).le
  have take (m : Menu p) := maximize (T:=T) (P:=P)
    (fun v => ⟨id,trivial_test _ pt⟩) (fun v => lost T (A v) m) (uniform m)
  choose e cost move using take
  have hp := primeP_prime.pos.trans_le (a.big.trans (pr.trans c.low))
  exact ⟨⟨c.time,c.low,c.high,fun _ => c.time,fun _ => ⟨hp,le_rfl⟩,e,cost,
    fun m v b h g => move m v b (fun z hz => ⟨h z hz,g z hz⟩)⟩⟩

theorem vertices (core : Core T) (place : PlaceEstimate T) : VertexEstimate T := by
  intro V _ π A p r k a i j ji ik
  obtain ⟨c⟩ := place a i j ji ik
  exact c.trials core a

theorem positive (place : ∀ T : Table Ground, Envelope T → PlaceEstimate T)
    (arch : ∀ T : Table Ground, Envelope T → ComplexEstimate T) :
    checkProposed = true :=
  positive_of_colors (fun T env => estimates env
    (from_vertices env.charts.core (vertices env.charts.core (place T env)))) arch

#print axioms positive
end ConcreteF.Windows.Colors
