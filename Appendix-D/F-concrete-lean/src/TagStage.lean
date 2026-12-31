import TagRenew

/-! Retain the actual common width as the lower clock of the first stage. -/
open scoped Classical NumberField BigOperators
open NumberField RationalSections RationalSections.Localization
open RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.CRT
open ConcreteF.TriEnergy.Residual.FixedField (sites sites_arch sites_fin)
open ExplicitCurve (P E)
noncomputable section
namespace ConcreteF.Windows.Initial
set_option maxHeartbeats 1100000
set_option maxRecDepth 4200
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

variable {T : Table Ground} {x : ℕ} (o : Offer T x)


theorem width_floor : x ≤ o.w 0 := o.old.trans ((E.grows _).trans (o.earlier 0))

theorem range_exit {z : ℕ} (hi : z ≤ jump 500000 (o.w 0)) : horizon z ≤ out x :=
  ((jump 400000).mono hi).trans ((jump_comp (by decide : 400000 < 620000)
    (by decide : 500000 < 620000)).trans ((o.cost 0).trans
    ((limit_clock x).trans (jump_order (by decide) _))))

theorem count_width : Fintype.card ↥(labels o) ≤ first (o.w 0) := by
  rw [Fintype.card_coe]
  exact (support_count_le_E o.big (E.grows _) (P.grows _)).trans
    ((E.mono (o.earlier 0)).trans (E_le_jump _ _))

theorem height_width (v : ↥(labels o)) : Ideal.absNorm v.val.asIdeal ≤ first (o.w 0) :=
  (mem_primeList.mp v.property).trans ((o.earlier 0).trans (first_ge _))

structure EarlyMovement where
  atTime : ℕ
  after : o.w 0 ≤ atTime
  before : atTime ≤ jump 500000 (o.w 0)
  n : ↥(labels o) → ℕ
  positive : ∀ v, NeZero (n v)
  depths : ∀ v, n v ≤ first atTime
  err : ↥(labels o) → ℝ
  sum : ∑ v, err v ≤ allowance
  move : ∀ v, CongruenceLaw v.val (n v) omegaK (horizon atTime)
    (Final.cut T.wt (tag o v)) T.colors (err v)

def firstAt (core : Core T) (h : Outer x) (ex : ComplexOnly o) (mv : EarlyMovement o) : First T x where
  limits := h
  clock := mv.atTime
  enters := (width_floor o).trans mv.after
  exits := range_exit o mv.before
  V := ↥(labels o)
  finite := inferInstance
  populated := labels_nonempty o
  p := Subtype.val
  injective := Subtype.val_injective
  n := mv.n
  positive := mv.positive
  count := (count_width o).trans ((jump 100000).mono mv.after)
  norms v := (height_width o v).trans ((jump 100000).mono mv.after)
  depths := mv.depths
  tag := tag o
  safe _ _ e := e.2.1
  initial _ _ e := e.1
  disj := unique o
  cover := cover o core ex
  err := mv.err
  sum := mv.sum
  move := mv.move


theorem room_for_fresh (mv : EarlyMovement o) (j : ℕ) (hj : j ≤ 500000) :
    jump (j+8) (horizon mv.atTime) ≤ jump 620000 (o.w 0) := by
  have z : horizon mv.atTime ≤ jump 510000 (o.w 0) :=
    ((jump 400000).mono mv.before).trans (jump_comp (by decide) (by decide))
  exact ((jump (j+8)).mono z).trans (jump_comp (by omega) (by decide))

end ConcreteF.Windows.Initial

namespace ConcreteF.Windows
structure Initial.StagePlan {T : Table Ground} {x : ℕ} (core : Core T)
    (hx : Outer x) (o : Initial.Offer T x) where
  complex : Initial.ComplexOnly o
  move : Initial.EarlyMovement o
  later : let a := Initial.firstAt o core hx complex move
          ∀ y, Inner a.clock y → ∃ b : Second a y, b.Early ∧
            (∀ p t, Nonempty (Alignment T (plane y) RatFunc.X (b.transportMid p t) b.M)) ∧
            (∀ p t, Nonempty (Alignment T b.originalList (b.side p t) (b.transportParent p t) b.A))

def StageProblem := ∀ (T : Table Ground) (core : Core T) (x : ℕ) (hx : Outer x)
    (o : Initial.Offer T x), Initial.Live o → Nonempty (Initial.StagePlan core hx o)

theorem positive_of_stages (h : StageProblem) : checkProposed = true := by
  apply positive_of_witnesses
  intro T core x hx
  obtain ⟨o,large,same⟩ := Initial.long_offer core hx
  obtain ⟨r⟩ := h T core x hx o ⟨large,same⟩
  refine ⟨Initial.firstAt o core hx r.complex r.move,?_⟩
  intro y hy
  obtain ⟨b,early,mid,parent⟩ := r.later y hy
  exact ⟨b,Second.early_branches core early,mid,parent,b.actual_rays core⟩

#print axioms positive_of_stages
end ConcreteF.Windows
