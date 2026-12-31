import TagRight

/-! Both comparisons and the final reduction using right-hand readings only. -/
open scoped Classical NumberField
open NumberField RationalSections RationalSections.Localization RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.Physical ConcreteF.TriEnergy ConcreteF.TriEnergy.Positive
open ConcreteF.Motions ConcreteF.SecondChart
open RatFunc (X)
open ExplicitCurve (P E)
noncomputable section
namespace ConcreteF.Windows.Initial
set_option maxHeartbeats 650000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {T : Table Ground} {x y : ℕ} {o : Offer T x}
  {core : Core T} {hx : Outer x} {ex : ComplexOnly o} {mv : EarlyMovement o}
  (b : Second (firstAt o core hx ex mv) y)

structure Both : Prop where
  time : b.Early
  middle : Nonempty (Reading o (plane y) X b.M (late b.clock))
  parent : ∀ p t, Nonempty (Reading o b.originalList (b.side p t) b.A (late b.clock))

theorem starts : priceSeed x ≤ late b.clock ∧ o.w 0 ≤ late b.clock := by
  have c : o.w 0 ≤ b.clock := mv.after.trans (b.range.startAt.trans b.enters)
  exact ⟨jump_le (by decide : 3 ≤ 70000) ((width_floor o).trans c),c.trans (late_ge _)⟩

theorem tests (live : Live o) (work : Both b) : b.Tests := by
  have paid := b.below
  have top := (Regular.p100 b.prime_late)
  have room : late b.clock + 2 ≤ P (late b.clock) :=
    (Nat.add_le_add le_rfl (by decide : 2 ≤ 9)).trans (plus_nine top)
  obtain ⟨seed,old⟩ := starts b
  refine ⟨Second.early_branches core work.time,?_,?_,b.actual_rays core⟩
  · intro p t
    obtain ⟨r⟩ := work.middle
    have labels := (plane_depth y).trans (opSet_mono omegaK
      ((Nat.add_le_add_right b.old_fit 2).trans room))
    exact read_chart o core hx live paid seed old (b.scales.ready_pole p t).base
      (charts_mid _) labels (plane_linear y) (opSet_X _ _)
      ⟨1,0,by simp [lin]⟩ RatFunc.X_ne_zero r
  intro p t
  obtain ⟨r⟩ := work.parent p t
  have le : b.nets.bound+5 ≤ late b.clock := by have := b.caller_bound; omega
  exact read_chart o core hx live paid seed old (b.scales.ready_pole p t).total
    (charts_parent _) (b.original_small.trans (opSet_mono omegaK (le.trans (P.grows _))))
    b.original_linear (opSet_mono _ (b.side_fit.trans (P.grows _)) (b.side_small p t))
    (b.side_linear p t) (b.side_ne p t) r

structure Plan (core : Core T) (hx : Outer x) (o : Offer T x) where
  complex : ComplexOnly o
  move : EarlyMovement o
  later : let a := firstAt o core hx complex move
          ∀ y, Inner a.clock y → ∃ b : Second a y, Both b

end ConcreteF.Windows.Initial
namespace ConcreteF.Windows
def ObservationProblem := ∀ (T : Table Ground) (core : Core T) (x : ℕ) (hx : Outer x)
    (o : Initial.Offer T x), Initial.Live o → Nonempty (Initial.Plan core hx o)

theorem positive_of_observations (h : ObservationProblem) : checkProposed = true := by
  apply positive_of_localization
  intro T core x hx
  obtain ⟨o,large,same⟩ := Initial.long_offer core hx
  obtain ⟨r⟩ := h T core x hx o ⟨large,same⟩
  refine ⟨Initial.firstAt o core hx r.complex r.move,?_⟩
  intro y hy
  obtain ⟨b,hb⟩ := r.later y hy
  exact ⟨b,Initial.tests b ⟨large,same⟩ hb⟩

#print axioms positive_of_observations
end ConcreteF.Windows
