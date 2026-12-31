import Stage
import ChartNetBudget

/-!
# Nets for the stage of the prescribed family

The constructor takes only the sizes of the place data, the requested
positive depths and the earlier list of points. Its output contains both
actual sets of representatives, together with all the depth inequalities.
-/
open scoped Classical NumberField
open NumberField
open RationalSections
open RationalSections.LabelHeight
open ConcreteF.SecondChart ConcreteF.Final ConcreteF.CRT
open ExplicitCurve (P)
noncomputable section
namespace ConcreteF.Scales
set_option exponentiation.threshold 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000

local instance order_ne : NeZero (3*primeP) := ⟨order_pos.ne'⟩
local instance order_rat_ne : NeZero ((3*primeP : ℕ) : ℚ) :=
  ⟨Nat.cast_ne_zero.mpr order_pos.ne'⟩
local instance fixed_cyclo : IsCyclotomicExtension {3*primeP} ℚ Ground :=
  CyclotomicField.isCyclotomicExtension _ _

variable {Q : Scales} {d : ℕ}
    {b s : Q.V → ℕ} {B : Finset (Pt Ground)}

def Nets.build (hd : Q.d ≤ d) (h : Inputs Q.place b s B d) : Q.Nets where
  baseDepth := b
  planeDepth := enlarged Q.place s B
  compareDepth := s
  posBase := fun v => ⟨(h.first v).1.ne'⟩
  posPlane := enlarged_ne Q.place s B (fun v => (h.second v).1)
  baseReps := localLift omegaK_primitive Q.place b
  planeReps := localLift omegaK_primitive Q.place (enlarged Q.place s B)
  bound := P (P d)
  baseOK := net_ready omegaK_primitive _ _ h.first_bound
  planeOK := net_ready omegaK_primitive _ _ h.second_bound
  depth := (Nat.add_le_add hd (by decide : 5 ≤ 9)).trans
    ((plus_nine h.large).trans (P.grows _))
  room := operation_room h.large h.work
  old := B
  smallList := fun r hr => (h.old r hr).mono ((P.grows _).trans (P.grows _))
  sufficient := fun _ => Nat.le_refl _

/-- This is the inner stage count used in Note A. -/
def Nets.innerCount (N : Q.Nets) : ℕ :=
  2^30 * (Fintype.card (DSlots Q.place N.baseDepth) + 1)

theorem Nets.build_count (hd : Q.d ≤ d) (h : Inputs Q.place b s B d) :
    (Nets.build hd h).innerCount ≤ 2^30 * (P d+1) :=
  Nat.mul_le_mul_left _ (Nat.succ_le_succ h.card.1)

theorem Nets.reference {T : Table Ground} (N : Q.Nets) (core : Core T)
    (i : DSlots Q.place N.baseDepth) :
    mass T.wt (slotEvent N.baseReps T.colors i) = 1 :=
  slot_mass N.baseOK core.law
    (opSet_mono _ ((Nat.add_le_add_left (by decide : (3:ℕ) ≤ 9) _).trans N.room)) i

theorem Nets.moved (N : Q.Nets) :
    aUnion N.planeReps N.old ⊆ opSet omegaK actionDepth :=
  (aUnion_mem N.planeOK N.smallList).trans
    (opSet_mono _ ((Nat.add_le_add_left (by decide : (5:ℕ) ≤ 9) _).trans N.room))

theorem Nets.moved_coordinate (N : Q.Nets) :
    ∀ p ∈ movedList N.planeReps N.old, Bdd omegaK actionDepth p :=
  fun p hp => (movedList_bdd N.planeOK N.smallList p hp).mono
    ((Nat.add_le_add_left (by decide : (4:ℕ) ≤ 9) _).trans N.room)

#print axioms Nets.build
#print axioms Nets.build_count
#print axioms Nets.reference
#print axioms Nets.moved

end ConcreteF.Scales
