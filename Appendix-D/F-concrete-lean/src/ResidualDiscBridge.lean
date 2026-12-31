import ResidualDisc
import ResidualProductTV
import ResidualSample

/-! # Complex-coordinate data for the finite refinement -/

open MeasureTheory Set Filter Metric
open scoped Classical
noncomputable section
namespace ConcreteF.TriEnergy.Residual

def discProject (mesh : ℝ) (N : ℕ) (x : ℂ) : ↥(discGrid mesh N) :=
  if h : discRound mesh x ∈ discGrid mesh N then ⟨discRound mesh x,h⟩
  else ⟨1,by simp [discGrid]⟩

theorem discProject_fibers (mesh : ℝ) (N : ℕ) : Fibers (discProject mesh N) := by
  have h := discRound_measurable mesh
  have hs : MeasurableSet {x : ℂ | discRound mesh x ∈ discGrid mesh N} :=
    h ((discGrid mesh N).measurableSet)
  let g : ℂ → ℂ := fun x => if discRound mesh x ∈ discGrid mesh N then discRound mesh x else 1
  have hg : Measurable g := Measurable.ite hs h measurable_const
  intro s
  have e : {x | discProject mesh N x = s} = {x | g x = s.val} := by
    ext x; simp only [mem_ofPred_eq,discProject,g]
    split <;> simp only [Subtype.ext_iff]
  rw [e]
  exact measurableSet_eq_fun hg measurable_const

variable {a e b B m r : ℝ} {c : ℂ}

theorem discLaw_loss (ha : 0 ≤ a) (ha' : a ≤ 1) (hr : 0 < r) (hb : b ≤ a*r) :
    (discLaw c r).real {z : ℂ | b ≤ ‖z‖}ᶜ ≤ a := by
  let _ := discLaw_probability c hr
  refine (measureReal_mono ?_).trans (discLaw_small c hr ha ha')
  exact fun z h => (lt_of_not_ge (show ¬ b ≤ ‖z‖ from h)).le.trans hb

theorem discLaw_first (ha : 0 < a) (ha' : a < 1/10)
    (hB : ‖c‖ ≤ B) (hm : 0 < m) (hr : m ≤ r) (he : e ≤ a*m/(B+m)) :
    ∀ᵐ y ∂discLaw 1 e, TV (12*a) (discLaw c r)
      ((discLaw c r).map fun x => x*y) := by
  filter_upwards [discLaw_supported 1 e] with y hy f hf unit
  rw [mem_closedBall,dist_eq_norm] at hy
  rw [show (fun x : ℂ => x*y) = (fun x : ℂ => y*x) from funext fun x => mul_comm _ _]
  exact discLaw_near_one_uniform ha ha' hB hm hr he hy hf unit

theorem discLaw_second (ha : 0 < a) (ha' : a < 1/10)
    (he : 0 < e) (he' : e ≤ 1) (hb : 0 < b) (hB : ‖c‖ + r ≤ B) :
    ∀ᵐ x ∂discLaw c r, x ∈ {z : ℂ | b ≤ ‖z‖} → TV (12*a)
      ((discLaw 1 e).map fun y => x*y)
      ((discLaw 1 e).map fun y =>
        (discProject (discMesh a e b) (discSize a e b B) x).val*y) := by
  filter_upwards [discLaw_supported c r] with x hx h f hf unit
  rw [mem_closedBall,dist_eq_norm] at hx
  have le : ‖x‖ ≤ B := by
    have e₁ := norm_add_le (x-c) c
    rw [sub_add_cancel] at e₁
    linarith
  have inc := discRound_mem (discMesh_pos ha he hb) (le.trans (discSize_bound ha he hb))
  simp only [discProject,dif_pos inc]
  exact discLaw_round ha ha' he he' hb h hf unit

#print axioms discLaw_first
#print axioms discLaw_second
#print axioms discLaw_loss
#print axioms discProject_fibers
end ConcreteF.TriEnergy.Residual
