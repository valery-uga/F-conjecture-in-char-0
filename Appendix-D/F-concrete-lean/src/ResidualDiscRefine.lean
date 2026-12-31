import ResidualDiscBridge
import ResidualProductBox

/-! # A common finite disk grid and a single reference radius -/

open MeasureTheory Metric Set
open scoped Classical
noncomputable section
namespace ConcreteF.TriEnergy.Residual

abbrev discReps (a e b U : ℝ) := ↥(discGrid (discMesh a e b) (discSize a e b U))

theorem discReps_nonzero {a e b U : ℝ} (i : discReps a e b U) : i.val ≠ 0 :=
  discGrid_nonzero _ _ i.property

def projectDisc (a e b U : ℝ) : ℂ → discReps a e b U :=
  discProject (discMesh a e b) (discSize a e b U)

variable {a e b B U m r : ℝ} {c : ℂ}
    (ha : 0 < a) (ha' : a < 1/10)
    (hB : ‖c‖ ≤ B) (hm : 0 < m) (hr : m ≤ r) (hU : ‖c‖+r ≤ U)
    (he : 0 < e) (he' : e ≤ a*m/(B+m)) (hb : 0 < b) (hb' : b ≤ a*m)

include ha ha' hB hm hr hU he he' hb hb'

theorem discLaw_refinement :
    LocalRefinement (discLaw c r) (discLaw 1 e) (fun p => p.1*p.2)
      (projectDisc a e b U) Subtype.val a (12*a) (12*a) := by
  have hB0 := (norm_nonneg _).trans hB
  have h1 : e ≤ 1 := he'.trans ((div_le_iff₀ (by positivity)).mpr
    (by nlinarith))
  refine ⟨measurable_fst.mul measurable_snd,discProject_fibers _ _,by positivity,
    discLaw_first ha ha' hB hm hr he',{z : ℂ | b ≤ ‖z‖},
    measurableSet_le measurable_const measurable_id.norm,
    discLaw_loss ha.le (by linarith) (hm.trans_le hr)
      (hb'.trans (mul_le_mul_of_nonneg_left hr ha.le)),?_⟩
  exact discLaw_second ha ha' he h1 hb hU

theorem discLaw_mixture :
    ∃ q : Law (discReps a e b U), Atomic (discLaw c r) (projectDisc a e b U) q ∧
      ∀ f : ℂ → ℝ, Measurable f → (∀ z, |f z| ≤ 1) →
        |(∫ z, f z ∂discLaw c r) -
          q.eval (fun i => ∫ y, f (i.val * y) ∂discLaw 1 e)| ≤ 26*a := by
  let _ := discLaw_probability c (hm.trans_le hr)
  let _ := discLaw_probability 1 he
  obtain ⟨q,hq,estimate⟩ := (discLaw_refinement ha ha' hB hm hr hU he he' hb hb').refine
  exact ⟨q,hq,fun f hf hb => (estimate f hf hb).trans_eq (by ring)⟩

#print axioms discLaw_refinement
#print axioms discLaw_mixture

end ConcreteF.TriEnergy.Residual
