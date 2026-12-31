import Stage
import FRPoleBridge

/-!
# Applying the supported-branch calculation at the actual scales

The two Hesse quotients can have different depths. The early bound n
pays for the chosen period probes and their return tests. The parent
needs the images of these labels under its particular change of chart.
No simultaneous motion of every label in the entire final box is assumed.
-/

open scoped NumberField Classical
open NumberField RationalSections RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.SecondChart ConcreteF.Physical
open ConcreteF.Final.PoleData ConcreteF.Motions
noncomputable section
namespace ConcreteF.Scales

set_option exponentiation.threshold 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

local instance order_ne : NeZero (3*primeP) := ⟨order_pos.ne'⟩
local instance order_rat_ne : NeZero ((3*primeP : ℕ) : ℚ) :=
  ⟨Nat.cast_ne_zero.mpr order_pos.ne'⟩
local instance fixed_cyclo : IsCyclotomicExtension {3*primeP} ℚ Ground :=
  CyclotomicField.isCyclotomicExtension _ _

variable (Q : Scales)
abbrev PoleArguments := PoleSample Q.L zetaO
abbrev Constants := ∀ v : Q.V, Q.R' v
def periodDepth : ℕ := max (Q.d + 8) (CRT.liftDepth (3*primeP) (CRT.modulus Q.place Q.n))

structure PoleRoom (n : ℕ) : Prop where
  depth : ∀ v, shiftDepth Q.periodDepth (Q.R' v) Q.Constants Q.PoleArguments + 11 ≤ n
  room : Q.d + 10 + n + 4 ≤ actionDepth

/-- Precisely the application of the horizontal estimate in the
normalized plane on the earlier regular pieces E. -/
def RayInputs (T : Table Ground) (n : ℕ) (ξ : Q.V → Ground)
    (a : Q.Draw) (t : TripleIndex) (E : Q.V → T.Active → Prop) :=
  PoleTrials T omegaK (fun _ => n) (jointPeriods Q.G Q.L Q.G' Q.L' zetaO)
    (poleLift Q.G') (poleArgument Q.G Q.L zetaO) ξ (t,a) E

private theorem raisedLocal {k V : Type} [Field k] [NumberField k] [Fintype V]
    {n : ℕ} [NeZero n] [IsCyclotomicExtension {n} ℚ k] {w : k}
    (hw : IsPrimitiveRoot w n) (π : V → RationalSections.Localization.PrimeOf k) (m : V → ℕ)
    (v : V) (b : ℕ) :
    (CRT.localLift hw π m v).SmallLifts w (max b (CRT.liftDepth n (CRT.modulus π m))) :=
  enlargeLifts (le_max_right _ _) (CRT.localLift_small hw π m v)

private theorem raisedGlobal {k V : Type} [Field k] [NumberField k] [Fintype V]
    {n : ℕ} [NeZero n] [IsCyclotomicExtension {n} ℚ k] {w : k}
    (hw : IsPrimitiveRoot w n) (π : V → RationalSections.Localization.PrimeOf k) (m : V → ℕ)
    (inj : Function.Injective π) (b : ℕ) :
    (CRT.jointLift hw π m inj).SmallLifts w (max b (CRT.liftDepth n (CRT.modulus π m))) :=
  enlargeLifts (le_max_right _ _) (CRT.jointLift_small hw π m inj)

theorem for_period_base (v : Q.V) : (Q.L' v).SmallLifts omegaK Q.periodDepth :=
  raisedLocal omegaK_primitive Q.place Q.n v (Q.d+8)

theorem for_period_constants : Q.G'.SmallLifts omegaK Q.periodDepth :=
  raisedGlobal omegaK_primitive Q.place Q.n Q.inj (Q.d+8)

theorem global_short (a : Q.Draw) (i : Rooted.Hesse) :
    Bdd omegaK (Q.d+5) (globalPt Q.G zetaO (fun v => (a v).val) i) :=
  small_draw Q.root_mem (liftMatrix_small Q.global_small (fun v => (a v).val)) i

theorem for_period_pole (j : Q.PoleArguments) :
    RatFunc.C (poleArgument Q.G Q.L zetaO j) ∈ opSet omegaK Q.periodDepth :=
  opSet_mono _ (le_max_left _ _) (pole_mem (Q.global_short j.2 j.1.val.1)
    (Q.global_short j.2 j.1.val.2.1) (Q.global_short j.2 j.1.val.2.2))

theorem period_ne (j : Q.PoleArguments) (z : Bool) :
    poleArgument Q.G Q.L zetaO j - endpoint Ground z ≠ 0 := by
  obtain ⟨v⟩ := Q.inhabited
  have red := poleC_reduces Q.same Q.red Q.link zetaO v j
  exact (red.sub (endpoint_reduces (Q.L' v) z)).ne_zero
    (denom_unit (poleC_units Q.same Q.red Q.link zetaO v) j z).ne_zero

theorem ready_pole (a : Q.Draw) (t : TripleIndex) :
    Ready omegaK actionDepth (Q.good a t) := by
  have r := Q.room
  have g := Q.good a t
  have hx := Q.global_short a t.val.1
  have hy := Q.global_short a t.val.2.1
  have hz := Q.global_short a t.val.2.2
  exact ⟨(small_gT g hx hy hz).mono (by omega),(small_aT g hy hz).mono (by omega),
    (small_bt g hx hy hz).mono (by omega)⟩

variable {T : Table Ground} {n : ℕ} {ξ : Q.V → Ground}
    {C B' : Finset (RatFunc Ground)} {piece support : T.Active → Prop}
    {E : Q.V → T.Active → Prop}

theorem comparison_labels (room : Q.PoleRoom n)
    (offsets : JointOffsets Q.G Q.L Q.G' Q.L' zetaO ξ)
    (j : Q.PoleArguments) (v : Q.V) (q : Check (Q.R' v) Q.Constants Q.PoleArguments) :
    ((jointPeriods Q.G Q.L Q.G' Q.L' zetaO v).pair (poleLift Q.G')
      (poleArgument Q.G Q.L zetaO) (ξ v) j q).Listed (opSet omegaK n) :=
  pair_listed (Q.for_period_base v) Q.for_period_constants Q.for_period_pole
    (offsets v) j q (room.depth v)

theorem period_anchor_labels (room : Q.PoleRoom n)
    (offsets : JointOffsets Q.G Q.L Q.G' Q.L' zetaO ξ)
    (v : Q.V) (z : Bool) (a : Word (Q.R' v) (Arguments Q.PoleArguments Q.Constants)) :
    let s := (jointPeriods Q.G Q.L Q.G' Q.L' zetaO v).shift (ξ v) a
    Table.poleRay z s ∈ opSet omegaK n ∧ Table.poleRay z (1+s) ∈ opSet omegaK n := by
  have b := period_shifts (Q.for_period_base v) Q.for_period_constants Q.for_period_pole
    (offsets v) z a
  have h : shiftDepth Q.periodDepth (Q.R' v) Q.Constants Q.PoleArguments + 3 ≤ n :=
    (Nat.add_le_add_left (by decide : 3 ≤ 11) _).trans (room.depth v)
  exact ⟨opSet_mono _ h b.1, opSet_mono _ h b.2⟩

/-- This conclusion can be used verbatim as the force field of Comparisons. -/
theorem pole_force (core : Core T) (a : Q.Draw) (t : TripleIndex)
    (branch : Branch T omegaK actionDepth (Q.good a t) C B' piece support)
    (room : Q.PoleRoom n) (offsets : JointOffsets Q.G Q.L Q.G' Q.L' zetaO ξ)
    (conf : parentConfined T (Q.good a t) piece support (opSet omegaK (Q.d+10+n+4)))
    (inputs : Q.RayInputs T n ξ a t E) :
    mass T.wt (fun i => piece i ∧ support i ∧
      ∃ v, E v (T.back (gT (Q.good a t)) i) ∧
        ¬ Q.orderPass T ξ v t (T.back (gT (Q.good a t)) i) a) ≤ allowance := by
  have h : n ≤ actionDepth :=
    (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)).trans room.room
  have hg : small omegaK (Q.d+10) (gT (Q.good a t)) :=
    small_gT (Q.good a t) (Q.global_short a t.val.1)
      (Q.global_short a t.val.2.1) (Q.global_short a t.val.2.2)
  exact force_of_trials core.tests (Q.ready_pole a t) branch (fun _ => n) (fun _ => h)
    (jointPeriods Q.G Q.L Q.G' Q.L' zetaO) (Pi.evalRingHom Q.R') (poleLift Q.G')
    (poleArgument Q.G Q.L zetaO) ξ (t,a) rfl (Q.period_ne (t,a))
    (fun v => (offsets v).choose_spec.2.2.2.1) (Q.comparison_labels room offsets (t,a))
    conf (fun _ _ hr => hg.act hr) inputs

#print axioms comparison_labels
#print axioms period_anchor_labels
#print axioms pole_force
end ConcreteF.Scales
