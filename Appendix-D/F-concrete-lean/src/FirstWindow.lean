import Plateau
import FRPoleMovement
/-!
# The first choice of places and the earlier list of certificates

The number of base representatives can affect the length of the second
chain. It is bounded before that chain starts. All motion tests here and
below are confined to an explicit depth strictly below the final table.
-/
open scoped NumberField Classical BigOperators
open NumberField RationalSections RationalSections.Localization
open ConcreteF.Final ConcreteF.Physical ConcreteF.SecondChart ConcreteF.CRT
open ExplicitCurve (P E)
noncomputable section
namespace ConcreteF.Windows

set_option exponentiation.threshold 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
local instance order_ne : NeZero (3*primeP) := ⟨order_pos.ne'⟩
local instance order_rat_ne : NeZero ((3*primeP : ℕ) : ℚ) :=
  ⟨Nat.cast_ne_zero.mpr order_pos.ne'⟩
local instance fixed_cyclo : IsCyclotomicExtension {3*primeP} ℚ Ground :=
  CyclotomicField.isCyclotomicExtension _ _

theorem first_work {x : ℕ} (hx : Outer x) : first x ≤ depth 999993 :=
  ((jump 100000).mono hx.2).trans (jump_depth (by decide) (by decide))

theorem first_large {x : ℕ} (hx : Outer x) : 100 ≤ first x :=
  (by decide : 100 ≤ 2^32).trans (hx.bit.trans (first_ge _))

theorem late_extra (y : ℕ) (hy : 100 ≤ y) :
    P (P (P (middle y))) + 9 ≤ late y := by
  have h := hy.trans ((middle_ge y).trans
    ((P.grows _).trans ((P.grows _).trans (P.grows _))))
  have one {i : ℕ} {z : ℕ} (g : z ≤ jump i y) : P z ≤ jump (i+1) y :=
    (P.mono g).trans ((P_le_jump i _).trans (jump_twice i y))
  exact (plus_nine h).trans ((one (one (one (one
    (show middle y ≤ jump 10000 y from le_rfl))))).trans
    (jump_order (by decide : 10000+1+1+1+1 ≤ 70000) _))

theorem narrow {V : Type} [Fintype V] {T : Table Ground}
    {p : V → PrimeOf Ground} {n : V → ℕ} {d : ℕ}
    {A : V → T.Active → Prop} {e : V → ℝ}
    (move : ∀ v, CongruenceLaw (p v) (n v) omegaK d
      (Final.cut T.wt (A v)) T.colors (e v))
    (err : ∑ v, e v ≤ allowance) : BaseMovement T omegaK d A p n := by
  intro r short bound close
  refine (Finset.sum_le_sum (s := Finset.univ) (fun v _ => ?_)).trans err
  have h0 : shortPt omegaK d (1,0) := by
    simp [shortPt,opSet_one,opSet_zero]
  have h1 : boundedPt (p v) (1,0) := by
    simp [boundedPt]
  have h := move v (r v) (1,0) (short v) h0 (bound v) h1 (close v)
  simpa only [mass_cut,sec,LabelHeight.lin,map_one,map_zero,one_mul,add_zero] using h

structure First (T : Table Ground) (x : ℕ) where
  limits : Outer x
  /-- This intermediate size is chosen with the places. It allows the
  procedure to revise the initial window after reading finite requests. -/
  clock : ℕ
  enters : x ≤ clock
  exits : horizon clock ≤ out x
  V : Type
  finite : Fintype V
  populated : Nonempty V
  p : V → PrimeOf Ground
  injective : Function.Injective p
  n : V → ℕ
  positive : ∀ v, NeZero (n v)
  count : letI := finite
          Fintype.card V ≤ first clock
  norms : ∀ v, Ideal.absNorm (p v).asIdeal ≤ first clock
  depths : ∀ v, n v ≤ first clock
  tag : V → T.Active → Prop
  safe : ∀ v i, tag v i → i.1.val ∈ T.safeOut omegaK actionDepth
  initial : ∀ v i, tag v i → childAt T x i
  disj : ∀ i v u, tag v i → tag u i → v = u
  cover : mass T.wt (fun i => childAt T x i ∧ ¬∃ v, tag v i) ≤ allowance
  err : V → ℝ
  sum : letI := finite
        ∑ v, err v ≤ allowance
  move : ∀ v, CongruenceLaw (p v) (n v) omegaK (horizon clock)
      (Final.cut T.wt (tag v)) T.colors (err v)

attribute [instance] First.finite First.populated First.positive

namespace First
variable {T : Table Ground} {x : ℕ} (a : First T x)

theorem enough : primeP ≤ first a.clock :=
  (a.limits.large.trans a.enters).trans (first_ge _)

theorem large : 100 ≤ first a.clock :=
  (by decide : 100 ≤ 2^32).trans ((a.limits.bit.trans a.enters).trans (first_ge _))

theorem work : first a.clock ≤ depth 999993 :=
  (jump_order (by decide : 100000 ≤ 400000) a.clock).trans
    (a.exits.trans ((out_next a.limits.2).trans
      (budgetAt_le (by decide : 800003 ≤ 999993))))

theorem data : Inputs a.p a.n a.n ∅ (first a.clock) :=
  ⟨a.enough,a.work,
    a.count,a.norms,fun v => ⟨NeZero.pos _,a.depths v⟩,
    fun v => ⟨NeZero.pos _,a.depths v⟩,by simp⟩

def D := localLift omegaK_primitive a.p a.n
theorem dready : NetReady a.D omegaK (P (P (first a.clock))) :=
  net_ready omegaK_primitive a.p a.n a.data.first_bound

theorem refs (core : Core T) (i : DSlots a.p a.n) :
    mass T.wt (slotEvent a.D T.colors i) = 1 := by
  have room := operation_room a.large a.work
  exact slot_mass a.dready core.law
    (opSet_mono _ ((Nat.add_le_add_left (by decide : 3 ≤ 9) _).trans room)) i

theorem find (core : Core T) :
    ∃ y, Inner a.clock y ∧ InnerQuiet T (slotEvent a.D T.colors) y :=
  choose_inner T (a.limits.bit.trans a.enters) _ (fun j => (a.refs core j).le) a.data.card.1

theorem base_motion : BaseMovement T omegaK (horizon a.clock) a.tag a.p a.n :=
  narrow a.move a.sum

def stages (y : ℕ) (outer : OuterQuiet T x)
    (inner : InnerQuiet T (slotEvent a.D T.colors) y) :
    Stages T.wt a.tag (DSlots a.p a.n) where
  earlier := childAt T x
  later := childAt T (out x)
  covered := a.cover
  outer := outer
  old := regularAt T y
  new := regularAt T (inside y)
  ref := slotEvent a.D T.colors
  inner := inner

theorem staged (y : ℕ) (outer : OuterQuiet T x)
    (inner : InnerQuiet T (slotEvent a.D T.colors) y) :
    Staged T (a.stages y outer inner) (plane (out x)) (plane y) (plane (inside y))
      (baseList a.D) :=
  ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ _ h => h⟩

end First
#print axioms First.find
#print axioms First.base_motion
#print axioms First.stages
end ConcreteF.Windows
