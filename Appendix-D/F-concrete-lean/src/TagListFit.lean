import TagStages

/-! The first net determines the second list independently of the later precision. -/
open scoped Classical NumberField
open NumberField RationalSections RationalSections.Localization RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.Physical ConcreteF.Motions ConcreteF.SecondChart ConcreteF.CRT
open ConcreteF.Windows.Regular (Tags)
open ExplicitCurve (E P)
noncomputable section
namespace ConcreteF.Windows
set_option maxHeartbeats 1200000
set_option maxRecDepth 4800
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
local instance tag_order_ne : NeZero (3*primeP) := ⟨order_pos.ne'⟩
local instance tag_order_rat_ne : NeZero ((3*primeP : ℕ) : ℚ) :=
  ⟨Nat.cast_ne_zero.mpr order_pos.ne'⟩
local instance tag_fixed_cyclo : IsCyclotomicExtension {3*primeP} ℚ Ground :=
  CyclotomicField.isCyclotomicExtension _ _
variable {T : Table Ground} {x y : ℕ} {a : First T x}

theorem inner_bound (a : First T x) (hy : Inner a.clock y) :
    inside y ≤ depth 800003 := hy.2.trans (a.exits.trans (out_next a.limits.2))

theorem inner_action (a : First T x) (hy : Inner a.clock y) : inside y ≤ actionDepth :=
  (inner_bound a hy).trans (budgetAt_le (by decide : 800003 ≤ 999997))

namespace Mid
variable (m : Mid a y)

theorem active_bound (hy : Inner a.clock y) : m.atTime ≤ depth 800003 :=
  m.cap.trans ((jump_order (by decide : 95000 ≤ 300000) y).trans (inner_bound a hy))

theorem inputs (hy : Inner a.clock y) :
    SecondChart.Inputs a.p a.n m.s (points y) m.atTime :=
  ⟨m.big hy,(m.active_bound hy).trans (budgetAt_le (by decide : 800003 ≤ 999993)),
   a.count.trans (m.old hy), fun v => (a.norms v).trans (m.old hy),
   fun v => ⟨NeZero.pos _, (a.depths v).trans (m.old hy)⟩, m.bound,
   fun v h => ((mem_points v).mp h).mono m.enters⟩

theorem later_bound (hy : Inner a.clock y) : movePlane m.atTime ≤ depth 800003 :=
  m.plane_cap.trans ((jump_order (by decide : 95001 ≤ 300000) y).trans (inner_bound a hy))

theorem next_cost :
    jump (76000+1200) (movePlane m.atTime) ≤ inside y :=
  ((jump _).mono m.plane_cap).trans (jump_comp (by decide) (by decide))
end Mid

theorem linear_list {B : Finset (RatFunc Ground)} {d n : ℕ}
    (labels : B ⊆ opSet omegaK d) (lin : ∀ v ∈ B, isSection v) (limit : d+5 ≤ n) :
    B ⊆ plane n := by
  intro v hv
  obtain ⟨a,b,rfl⟩ := lin v hv
  have vals := Row.lin_depth (labels hv)
  exact Finset.mem_image.mpr ⟨(a,b),(mem_points _).mpr
    ⟨opSet_mono _ limit vals.1,opSet_mono _ limit vals.2⟩,rfl⟩

namespace Finishing
variable {m : Mid a y} (z : Finishing m)

theorem list_fit (hy : Inner a.clock y) :
    (z.toSecond hy).originalList ⊆ plane (movePlane m.atTime) := by
  have inp := m.inputs hy
  let _ : ∀ v, NeZero (enlarged a.p m.s (points y) v) := enlarged_ne a.p m.s (points y) (fun v => (m.bound v).1)
  have ok := net_ready omegaK_primitive a.p (enlarged a.p m.s (points y)) inp.second_bound
  have le : m.atTime ≤ P (P m.atTime) := (P.grows _).trans (P.grows _)
  have labels := aUnion_mem ok (B:=points y) (fun v h => (inp.old v h).mono le)
  have hi := (Regular.p100 (m.big hy)).trans le
  have b : P (P m.atTime) ≤ jump 1 m.atTime :=
    (P.mono (P_le_jump 0 _)).trans ((P_le_jump 0 _).trans (jump_twice _ _))
  have bound : P (P m.atTime)+5+5 ≤ movePlane m.atTime :=
    (show _ ≤ 4*P (P m.atTime)+40 by omega).trans ((RayStage.fit hi).trans
      ((P_le_jump 0 _).trans (((jump 0).mono b).trans (jump_comp (by decide) (by decide)))))
  exact linear_list labels (z.toSecond hy).original_linear bound

#print axioms list_fit
end Finishing
end ConcreteF.Windows
