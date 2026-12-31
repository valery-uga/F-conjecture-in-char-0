import BranchGeometry

/-!
# Compatible sizes for the original and normalized certificates

The original probe board, including all tests for the missing pole,
is included in the coefficient plane below. There is room to enlarge
the board and then transport an entire regular certificate through the
inverse of the outside chart.
-/
open scoped Classical
open ExplicitCurve (E P)
open RationalSections RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.SecondChart ConcreteF.Physical
open ConcreteF.TriEnergy ConcreteF.BranchGeometry
noncomputable section
namespace ConcreteF.Windows

set_option maxHeartbeats 900000
set_option maxRecDepth 4096

theorem board_to_plane (Q : Scales) (n : ℕ) :
    board Q n ⊆ plane (depthOf Q n+5) := by
  intro r hr
  obtain ⟨mem,⟨a,b,rfl⟩⟩ := Finset.mem_filter.mp hr
  exact Finset.mem_image.mpr ⟨(a,b),(mem_points _).mpr (Row.lin_depth mem),rfl⟩

theorem original_pullback {x y z : Ground × Ground} (h : Good x y z)
    {j : ℕ} (hy : Bdd omegaK j y) (hz : Bdd omegaK j z) :
    ∀ r ∈ plane j, (aT h)⁻¹ r ∈ plane (j+7) := by
  intro r hr
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hr
  have z₀ : RatFunc.C (0 : Ground) ∈ opSet omegaK j := by rw [map_zero]; exact opSet_zero _ _
  have b : Bdd omegaK j (0,0) := ⟨z₀,z₀⟩
  have d : ABdd omegaK j (p,0,0) := ⟨(mem_points _).mp hp,z₀,z₀⟩
  exact Finset.mem_image.mpr ⟨_,(mem_points _).mpr (aPoint_bdd h hy hz d b),aT_inv_sec h p⟩

namespace Second
variable {T : Table Ground} {x y : ℕ} {a : First T x} (b : Second a y)

def boardDepth := depthOf b.scales (late b.clock)
def lowerPlane := b.boardDepth+5

theorem before : b.scales.d+14 ≤ late b.clock :=
  (show b.scales.d+14 ≤ b.nets.bound+9 by have := b.nets.depth; omega).trans b.caller_bound

theorem board_budget : b.lowerPlane + 7 ≤ P (late b.clock) := by
  have le := b.before
  have l := Price.large b.prime_late
  have sq := Nat.mul_le_mul_right (late b.clock) l
  have c := Row.cost_cube (show 100 ≤ late b.clock by omega)
  rw [pow_two] at c
  unfold lowerPlane boardDepth depthOf
  omega

theorem board_inside : b.lowerPlane + 7 ≤ inside y :=
  b.board_budget.trans ((Budget.ground_le_E _).trans b.exits)

theorem board_below : b.lowerPlane ≤ depth 999993 :=
  (Nat.le_add_right _ _).trans (b.board_inside.trans
    (b.range.2.trans (a.exits.trans ((out_next a.limits.2).trans
      (budgetAt_le (by decide : 800003 ≤ 999993))))))

theorem board_large : primeP ≤ b.boardDepth := b.prime_late.trans
  (show late b.clock ≤ b.scales.d+10+late b.clock+4 by omega)

theorem room_parent {j : ℕ} (lo : b.lowerPlane ≤ j)
    (hi : j+7 ≤ inside y) (p : b.scales.Draw) (t : TripleIndex)
    {χ : RatFunc Ground → Fin 4} (cert : Cert (plane j) χ) :
    Cert (plane (inside y)) (χ ∘ aT (b.scales.good p t)) := by
  have lower : b.scales.d+5 ≤ j := by
    unfold lowerPlane boardDepth depthOf at lo
    omega
  have hy := (b.scales.global_short p t.val.2.1).mono lower
  have hz := (b.scales.global_short p t.val.2.2).mono lower
  exact (cert.pull (b.scales.ready_pole p t).middle (original_pullback _ hy hz)).mono (plane_mono hi)

theorem board_bound : Row.maxCost b.boardDepth ≤ actionDepth := by
  have h : b.boardDepth ≤ b.lowerPlane := Nat.le_add_right _ _
  have e {j n : ℕ} (m : n ≤ depth j) : E n ≤ depth (j+1) :=
    (E.mono m).trans (growBudget _ _)
  exact (e (e (e (h.trans b.board_below)))).trans
    (budgetAt_le (by decide : 999993+1+1+1 ≤ 999997))

theorem weak_test (core : Core T) {α : ℝ} (ha : α ∈ Set.Ioc (0:ℝ) 1)
    (inv : α⁻¹ ≤ (b.boardDepth:ℝ)) {h : RatFunc Ground}
    (nh : h ≠ 0) (hf : isSection h) (ho : h ∈ opSet omegaK b.boardDepth)
    (U : T.Active → Prop) (sub : ∀ i, U i →
      Weak (board b.scales (late b.clock)) (T.colors i)) :
    TranslationExclusion T U (Row.tests omegaK b.boardDepth h) α (Row.precisionAt b.boardDepth) :=
  Row.weak_linear T ha ((by decide : 100 ≤ 256).trans (Price.large b.board_large))
    inv nh hf ho (Finset.filter_subset _ _) (fun _ hz => (Finset.mem_filter.mp hz).2)
    core.tests core.expand b.board_bound U sub

end Second
#print axioms board_to_plane
#print axioms original_pullback
#print axioms Second.board_inside
#print axioms Second.room_parent
#print axioms Second.weak_test
end ConcreteF.Windows
