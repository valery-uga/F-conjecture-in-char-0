import TagFrame

/-! The original radius pays for one extra change of coordinates. -/
open scoped Classical
open RationalSections.LabelHeight RationalSections RationalSections.Compactness
open ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy
open ExplicitCurve (P E)
noncomputable section
namespace ConcreteF.Windows
set_option maxRecDepth 5200
set_option exponentiation.threshold 8192
set_option maxHeartbeats 950000
attribute [local irreducible] ConcreteF.dimD ConcreteF.primeP
variable {T : Table Ground}

theorem reserve_cost : P (E (P actionDepth)) ≤ fixedDepth := by
  have a : E (P actionDepth) ≤ depth 999998 :=
    (Price.budget (P_le_jump 0 actionDepth)).trans
      (jump_depth (by decide : 1 < 999998) (by decide : 999997 < 999998))
  exact (P.mono a).trans (((P_le_jump 0 _).trans
    (jump_depth (by decide : 0 < 999999) (by decide : 999998 < 999999))).trans_eq ((depth_eq 999999).trans fixedDepth_eq.symm))

structure ChartCore (T : Table Ground) : Prop where
  core : Core T
  frame : ∀ m, small omegaK actionDepth m → Core (Pencil.frame T m)

theorem chart_input (de : decomposed fixedLabels) : ∃ T, ChartCore T := by
  have n := (show 100 ≤ (2:ℕ)^32 by decide).trans depth_lower
  obtain ⟨T,a,b,c,d⟩ := folner_table (n.trans (P.grows _)) reserve_cost de
  have room : actionDepth+3*actionDepth+16 ≤ P actionDepth :=
    (show _ ≤ 4*actionDepth+40 by omega).trans (RayStage.fit n)
  have all (m) (small : Motions.small omegaK actionDepth m) :=
    Pencil.core_in_frame small room a b c d
  have eq : Pencil.frame T 1 = T := by
    unfold Pencil.frame
    simp
  refine ⟨T,?_,all⟩
  exact eq ▸ all 1 (small.one _ _)

theorem positive_of_charts
    (supply : ∀ T : Table Ground, ChartCore T → Localized T) : checkProposed = true := by
  apply checkProposed_iff.mpr
  intro de
  obtain ⟨T,core⟩ := chart_input de
  exact incompatible core.core (supply T core)

#print axioms positive_of_charts
end ConcreteF.Windows
