import ReturnAxis

/-! A bounded change of the starting coordinates for Note O. -/
open scoped Classical
open RationalSections.LabelHeight RationalSections RationalSections.Compactness
open ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy ConcreteF.Pencil
open ExplicitCurve (P E)
noncomputable section
namespace ConcreteF.Windows
set_option maxRecDepth 4500
set_option maxHeartbeats 850000
attribute [local irreducible] ConcreteF.dimD ConcreteF.primeP
variable {T : Table Ground}

structure Nested (T : Table Ground) : Prop where
  env : Envelope T
  change : ∀ m, small omegaK actionDepth m → Envelope (frame T m)

theorem nested_input (de : decomposed fixedLabels) : ∃ T, Nested T := by
  have n := depth_big
  obtain ⟨T,a,b,c,d⟩ := folner_table (n.trans (P.grows _)) reserve_cost de
  have sq : 100*actionDepth ≤ actionDepth^2 := by rw [sq]; exact Nat.mul_le_mul_right _ n
  have room : actionDepth+3*(actionDepth+actionDepth^2+4)+16 ≤ P actionDepth :=
    (show _ ≤ 10*actionDepth*actionDepth by rw [mul_assoc,←pow_two]; omega).trans (WordEst.extra n)
  have all (m) (h : small omegaK (actionDepth+actionDepth^2+4) m) := core_in_frame h room a b c d
  refine ⟨T,fun m hm => all m (hm.mono (by omega)),?_⟩
  intro m hm g hg
  rw [compose_frames]
  exact all _ (hm.mul hg)

theorem positive_of_nested (supply : ∀ T : Table Ground, Nested T → Localized T) :
    checkProposed = true := by
  apply checkProposed_iff.mpr
  intro de
  obtain ⟨T,h⟩ := nested_input de
  exact incompatible h.env.charts.core (supply T h)

#print axioms positive_of_nested
end ConcreteF.Windows
