import RayPattern
import RayOuter
import RayInitialThird

/-! Inclusion of every comparison law of a singleton stage in the next scalar test. -/
open scoped Classical
open ConcreteF.RayLaw ConcreteF.RayInitial ConcreteF.Windows ConcreteF.RayStage
noncomputable section
namespace ConcreteF.RayPattern.Bundle
variable {u b : ℕ} {q : ℝ} {R : Law Ground}
variable (B : Bundle u b q R)

theorem one_mem (_B : Bundle u b q R) : 1 ∈ movers (jump 14 b) :=
  mem_movers.mpr ⟨one_ne_zero,cheap_one _ _⟩

theorem t_mem (j : ℕ) (hj : j < u^20) :
    (B.T (j+1)).support ⊆ movers (jump 14 b) :=
  fun x hx => mem_movers.mpr ⟨(B.T (j+1)).nz _ hx,
    (B.tsmall j hj x hx).rise (jump_order (by decide : 12 ≤ 14) b)⟩

theorem z_mem : B.Z.support ⊆ movers (jump 14 b) :=
  fun x hx => mem_movers.mpr ⟨B.Z.nz _ hx,
    (B.zsmall x hx).rise (jump_order (by decide : 12 ≤ 14) b)⟩

theorem recip_mem {c i : Ground} (cc : c = 0 ∨ c = 1)
    (mem : i ∈ indices (RayCount.indices B.V) c) (hi : i ≠ 0) :
    (recip B.Y hi).support ⊆ movers (jump 14 b) := by
  intro x hx
  have nz := (recip B.Y hi).nz _ hx
  obtain ⟨r,hr,rfl⟩ := (B.Y.map_mem _ _).mp hx
  have low := (show 100 ≤ 256 by decide).trans (B.hu.trans B.hb)
  have a := pay_four low (by decide : 12 < 14)
  have j := (B.ismall cc mem).rise (jump_order (by decide : 8 ≤ 12) b)
  exact mem_movers.mpr ⟨nz,(j.div (B.ysmall r hr)).rise (by omega)⟩

#print axioms one_mem
#print axioms t_mem
#print axioms z_mem
#print axioms recip_mem
end ConcreteF.RayPattern.Bundle
