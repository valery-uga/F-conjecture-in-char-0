import TagDirection

/-! The same fixed input supplies core estimates for nested parent-child charts. -/
open scoped Classical
open RationalSections.LabelHeight RationalSections RationalSections.Compactness
open ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy ConcreteF.Pencil
open ExplicitCurve (P E)
noncomputable section
namespace ConcreteF.Windows
set_option maxRecDepth 4500
set_option maxHeartbeats 800000
attribute [local irreducible] ConcreteF.dimD ConcreteF.primeP
variable {T : Table Ground}

def Envelope (T : Table Ground) :=
  ∀ m, small omegaK (actionDepth^2) m → Core (frame T m)

theorem compose_frames (T : Table Ground) (m n : Posn Ground) :
    frame (frame T m) n = frame T (m*n) := by
  simp only [frame,Finset.image_image,Function.comp_def,mul_inv_rev,mul_assoc]

theorem depth_big : 100 ≤ actionDepth :=
  (show 100 ≤ (2:ℕ)^32 by decide).trans depth_lower

theorem envelope_input (de : decomposed fixedLabels) : ∃ T, Envelope T := by
  have n := depth_big
  obtain ⟨T,a,b,c,d⟩ := folner_table (n.trans (P.grows _)) reserve_cost de
  have sq : 100*actionDepth ≤ actionDepth^2 := by rw [sq]; exact Nat.mul_le_mul_right _ n
  have room : actionDepth+3*actionDepth^2+16 ≤ P actionDepth :=
    (show _ ≤ 10*actionDepth*actionDepth by rw [mul_assoc,←pow_two]; omega).trans (WordEst.extra n)
  exact ⟨T,fun _ h => core_in_frame h room a b c d⟩

theorem Envelope.in_chart (h : Envelope T) {m : Posn Ground}
    (small : Motions.small omegaK actionDepth m) : ChartCore (frame T m) := by
  have sq : 100*actionDepth ≤ actionDepth^2 := by
    rw [sq]; exact Nat.mul_le_mul_right _ depth_big
  have n := depth_big
  refine ⟨h m (small.mono (by omega)),?_⟩
  intro g hg
  rw [compose_frames]
  exact h _ ((small.mul hg).mono (by omega))

theorem Envelope.charts (h : Envelope T) : ChartCore T := by
  have eq : frame T 1 = T := by simp [frame]
  exact eq ▸ h.in_chart (small.one _ _)

theorem positive_of_envelope
    (supply : ∀ T : Table Ground, Envelope T → Localized T) : checkProposed = true := by
  apply checkProposed_iff.mpr
  intro de
  obtain ⟨T,e⟩ := envelope_input de
  exact incompatible e.charts.core (supply T e)

#print axioms positive_of_envelope
end ConcreteF.Windows
