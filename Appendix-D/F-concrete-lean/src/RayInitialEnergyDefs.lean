import RayInitialControl
import RayLawOperations
import RayMatrixChange

/-! The scalar energy and the finite dilation hypotheses for Note D (8). -/
open scoped Classical
open ConcreteF.Final ConcreteF.RayLaw
open ConcreteF.RayMatrix (Scale UnitBound)
noncomputable section
namespace ConcreteF.RayInitial
variable {k : Type*} [Field k]

def energy (H R : Law k) (f : k → ℝ) := H.avg (fun h => (profile R f h)^2)

structure Step (H R Q S : Law k) (ω : ℝ) (w : k) : Prop where
  quotient : Q = S.quotient S
  pos : 0 ≤ ω
  nonzero : w ≠ 0
  wscale : Scale H ω w
  hscale : ∀ s ∈ S.support, Scale H ω s ∧ Scale H ω s⁻¹
  rwscale : ∀ r ∈ R.support, Scale H ω (r*w)⁻¹ ∧ Scale Q ω (r*w)⁻¹

theorem profile_unit {R : Law k} {f : k → ℝ} (b : UnitBound f) :
    UnitBound (profile R f) :=
  fun _ => R.avg_abs_le (fun _ _ => b _)

theorem energy_nonneg (H R : Law k) (f : k → ℝ) : 0 ≤ energy H R f :=
  H.avg_nonneg fun _ _ => sq_nonneg _

theorem energy_le {H R : Law k} {f : k → ℝ} (b : UnitBound f) :
    energy H R f ≤ 1 := by
  apply H.avg_le
  intro h _
  have h1 := profile_unit (R:=R) b h
  nlinarith [sq_abs (profile R f h),abs_nonneg (profile R f h)]

end ConcreteF.RayInitial
