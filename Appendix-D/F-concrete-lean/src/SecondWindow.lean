import FirstWindow
import FRPoleWindow
import FRPoleBudget

/-!
# The second choice of places and the interval for all auxiliary probes

The places and the first depths are inherited from First. The two
new depth functions control the intermediate rows and the original
observations. Neither the number of draws nor their individual matrices
is an input to any of the budget estimates here.
-/
open scoped NumberField Classical BigOperators
open NumberField RationalSections RationalSections.Localization
open ConcreteF.Final ConcreteF.Physical ConcreteF.SecondChart ConcreteF.CRT
open ExplicitCurve (P E)
noncomputable section
namespace ConcreteF.Windows

set_option exponentiation.threshold 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000

def probes (y : ℕ) := jump 60000 y

theorem old_le_probes (y : ℕ) : E (P (middle y)) ≤ probes y :=
  (E_le_jump 0 _).trans ((jump 0).mono ((P_le_jump 0 _).trans
    (jump_comp (by decide : 0 < 10001) (by decide : 10000 < 10001))) |>.trans
      (jump_comp (by decide : 0 < 60000) (by decide : 10001 < 60000)))

theorem probes_le (y : ℕ) : probes y ≤ late y :=
  jump_order (by decide : 60000 ≤ 70000) y

theorem late_extra_E {y : ℕ} (h : 100 ≤ y) : E (probes y) + 3 ≤ late y := by
  have e := (E_le_jump 0 (probes y)).trans
    (jump_comp (by decide : 0 < 60001) (by decide : 60000 < 60001))
  have b := h.trans ((jump 60001).grows y)
  exact (Nat.add_le_add e (by decide : 3 ≤ 9)).trans
    ((plus_nine b).trans ((P_le_jump 0 _).trans
    (jump_comp (by decide : 0 < 70000) (by decide : 60001 < 70000))))

variable {T : Table Ground} {x y : ℕ} {a : First T x}

/-- These are the sizes and precision data chosen at the second stage. -/
structure Second (a : First T x) (y : ℕ) where
  range : Inner a.clock y
  /-- Similarly the second choice may consume additional levels before
  declaring the two depths. -/
  clock : ℕ
  enters : y ≤ clock
  exits : E (late clock) ≤ inside y
  s : a.V → ℕ
  m : a.V → ℕ
  mids : ∀ v, 0 < s v ∧ s v ≤ middle clock
  depths : ∀ v, 0 < m v ∧ m v ≤ middle clock
  M : a.V → T.Active → Prop
  A : a.V → T.Active → Prop
  disj : ∀ i v u, A v i → A u i → v = u
  error : a.V → ℝ
  sum : ∑ v, error v ≤ 1/2^900
  earlier : PlaneMovement T omegaK (late clock) M a.p s (points y)
  observe : ∀ v, CongruenceLaw (a.p v) (m v) omegaK (P (middle clock)+5)
    (Final.cut T.wt (A v)) T.colors (error v)

namespace Second

variable (b : Second a y)
theorem large : 100 ≤ b.clock := (a.large.trans b.range.early).trans b.enters

theorem coverRoom : late b.clock ≤ horizon a.clock :=
  (E.grows _).trans (b.exits.trans b.range.2)

theorem below : late b.clock ≤ depth 999993 :=
  b.coverRoom.trans (a.exits.trans ((out_next a.limits.2).trans
    (budgetAt_le (by decide : 800003 ≤ 999993))))

theorem stages_le : P (middle y) ≤ late y :=
  (E.grows _).trans ((old_le_probes _).trans (probes_le y))

theorem init_le : first a.clock ≤ middle b.clock :=
  (b.range.early.trans b.enters).trans (middle_ge _)

theorem netInput : SecondChart.Inputs a.p a.n b.s (points y) (P (middle b.clock)) := by
  have u := b.init_le.trans (P.grows _)
  exact ⟨a.enough.trans u, stages_le.trans b.below,
    a.count.trans u, fun v => (a.norms v).trans u,
    fun v => ⟨NeZero.pos _, (a.depths v).trans u⟩,
    fun v => ⟨(b.mids v).1,(b.mids v).2.trans (P.grows _)⟩,
    fun v h => ((mem_points v).mp h).mono (b.enters.trans ((middle_ge _).trans (P.grows _)))⟩

theorem sizeFirst :
    liftDepth (3*primeP) (modulus a.p b.m) ≤ P (middle b.clock) :=
  lift_le_P (b.large.trans (middle_ge _)) (a.count.trans b.init_le)
    (fun v => (a.norms v).trans b.init_le)
    (fun v => (b.depths v).2.trans (by omega))
    (a.enough.trans b.init_le)

theorem sizes : P (middle b.clock) + 15 ≤ actionDepth := by
  have big := b.large.trans ((middle_ge _).trans (P.grows _))
  have j : P (middle b.clock)+9 ≤ P (P (middle b.clock)) := plus_nine big
  have r : P (P (middle b.clock)) + 9 ≤ actionDepth := operation_room
    (b.large.trans (middle_ge _))
    ((P.grows _).trans (stages_le.trans b.below))
  omega

theorem sizeSecond :
    liftDepth (3*primeP) (modulus a.p a.n) + 3 ≤ actionDepth := by
  have d := operation_room a.large a.work
  exact (Nat.add_le_add a.data.first_bound (by decide : 3 ≤ 9)).trans d

def scales : Scales where
  V := a.V
  fin := a.finite
  inhabited := a.populated
  place := a.p
  inj := a.injective
  m := b.m
  n := a.n
  hm v := ⟨(b.depths v).1.ne'⟩
  hn := a.positive
  d := P (middle b.clock)
  big := b.netInput.prime
  room := b.sizes
  first := b.sizeFirst
  second := sizeSecond (a:=a)

theorem cost : b.scales.PeriodSize (P (middle b.clock)) :=
  ⟨le_refl _, b.netInput.count, b.netInput.residue,
    fun v => (b.depths v).2.trans (P.grows _), fun v => (b.netInput.first v).2⟩

def nets : b.scales.Nets :=
  Scales.Nets.build le_rfl b.netInput

theorem earlyReady : b.scales.PoleRoom (probes b.clock) :=
  b.cost.room (old_le_probes b.clock)
    (((probes_le _).trans b.below).trans (budgetAt_le (by decide : 999993 ≤ 999996)))

theorem lateReady : b.scales.PoleRoom (late b.clock) :=
  b.cost.room ((old_le_probes _).trans (probes_le _))
    (b.below.trans (budgetAt_le (by decide : 999993 ≤ 999996)))

theorem later : E (probes b.clock) + 3 ≤ late b.clock := late_extra_E b.large

end Second
#print axioms Second.scales
#print axioms Second.earlyReady
#print axioms Second.lateReady
end ConcreteF.Windows
