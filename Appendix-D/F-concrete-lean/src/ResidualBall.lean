import ResidualCells
import ResidualProductTV

/-!
# Probability on a ball at a finite place

A local Haar measure is normalized on the specified ball. An affine
coordinate change pushes this probability exactly onto the target
ball. On a nonarchimedean field every small motion in the given
inequalities preserves the probability exactly.
-/

open MeasureTheory Set Metric Filter Topology TopologicalSpace
open scoped Classical ENNReal
noncomputable section
namespace ConcreteF.TriEnergy.Residual

variable {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K]
   {c a b : K} {r e : ℝ}

def ballBody (c : K) (r : ℝ) (hr : 0 < r) : PositiveCompacts K :=
  ⟨⟨closedBall c r,isCompact_closedBall _ _⟩,c,
   mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds c hr)⟩

def ballHaar (c : K) (r : ℝ) (hr : 0 < r) : Measure K :=
  Measure.addHaarMeasure (ballBody c r hr)

instance ballHaar_haar (c : K) (r : ℝ) (hr : 0 < r) :
    (ballHaar c r hr).IsAddHaarMeasure :=
  inferInstanceAs (Measure.IsAddHaarMeasure (Measure.addHaarMeasure (ballBody c r hr)))

theorem ballHaar_mass (c : K) (hr : 0 < r) : ballHaar c r hr (closedBall c r) = 1 :=
  Measure.addHaarMeasure_self (K₀ := ballBody c r hr)

def ballLaw (c : K) (r : ℝ) (hr : 0 < r) : Measure K :=
  (ballHaar c r hr).restrict (closedBall c r)

instance ballLaw_probability (c : K) (r : ℝ) (hr : 0 < r) :
    IsProbabilityMeasure (ballLaw c r hr) :=
  ⟨(Measure.restrict_apply_univ _).trans (ballHaar_mass c hr)⟩

theorem ballLaw_supported (c : K) (hr : 0 < r) :
    ∀ᵐ x ∂ballLaw c r hr, x ∈ closedBall c r :=
  ae_restrict_mem measurableSet_closedBall

theorem ballLaw_uniform (c : K) (hr : 0 < r) :
    UniformOn (ballLaw c r hr) (closedBall c r) := by
  intro s t hs ht h₁ h₂ z eq
  have pre : (fun x : K => x+z) ⁻¹' t = s := by
    rw [← eq,preimage_image_eq _ (fun _ _ h => add_right_cancel h)]
  rw [ballLaw,Measure.restrict_apply hs,Measure.restrict_apply ht,
    inter_eq_self_of_subset_left h₁,inter_eq_self_of_subset_left h₂]
  rw [← pre,measure_preimage_add_right]

theorem ballLaw_eq (hr : 0 < r) (he : 0 < e) (h : closedBall c r = closedBall b e) :
    ballLaw c r hr = ballLaw b e he := by
  have eq : ballBody c r hr = ballBody b e he := by
    exact PositiveCompacts.ext h
  simp only [ballLaw,ballHaar,h,eq]

theorem ballLaw_map (c b : K) (ha : a ≠ 0) (hr : 0 < r) :
    Measure.map (fun x => a*x+b) (ballLaw c r hr) =
      ballLaw (a*c+b) (‖a‖*r) (mul_pos (norm_pos_iff.mpr ha) hr) := by
  let μ := ballHaar c r hr
  let U := Units.mk0 a ha
  let d : K ≃ₜ+ K := { (Homeomorph.smul U : K ≃ₜ K) with map_add' := smul_add U }
  let F := fun x : K => a*x+b
  have me : Measurable F := by unfold F; fun_prop
  have pre : F ⁻¹' closedBall (a*c+b) (‖a‖*r) = closedBall c r := by
    ext x
    simp only [mem_preimage,F,mem_closedBall,dist_eq_norm,
      add_sub_add_right_eq_sub,← mul_sub,norm_mul]
    exact mul_le_mul_iff_right₀ (norm_pos_iff.mpr ha)
  have eq : μ.map F = μ.map d := by
    have _ := d.isAddHaarMeasure_map μ
    have p := (measurePreserving_add_right (μ.map d) b).map_eq
    have md : Measurable (d : K → K) := d.continuous.measurable
    rw [Measure.map_map (show Measurable (fun x : K => x+b) by fun_prop) md] at p
    exact p
  have mp : MeasurePreserving F μ (ballHaar (a*c+b) (‖a‖*r)
      (mul_pos (norm_pos_iff.mpr ha) hr)) := by
    have _ := d.isAddHaarMeasure_map μ
    refine ⟨me,(eq.trans ?_)⟩
    symm
    apply (Measure.addHaarMeasure_eq_iff (ballBody _ _ _) (μ.map d)).mpr
    change (μ.map d) (closedBall (a*c+b) (‖a‖*r)) = 1
    rw [← eq,Measure.map_apply me measurableSet_closedBall,pre]
    exact ballHaar_mass c hr
  have cut := mp.restrict_preimage
    (measurableSet_closedBall (x := a*c+b) (ε := ‖a‖*r))
  rw [pre] at cut
  exact cut.map_eq

variable [IsUltrametricDist K]

omit [ProperSpace K] [MeasurableSpace K] [BorelSpace K] in
theorem unit_close (ha : ‖a-1‖ < 1) : ‖a‖ = 1 := by
  have u := IsUltrametricDist.norm_add_le_max (a-1) (1:K)
  rw [sub_add_cancel,norm_one,max_eq_right ha.le] at u
  have v := IsUltrametricDist.norm_add_le_max (1-a) a
  rw [sub_add_cancel,norm_one,norm_sub_rev] at v
  exact le_antisymm u ((le_max_iff.mp v).resolve_left ha.not_ge)

theorem ballLaw_small_motion (hr : 0 < r) (ha : ‖a-1‖ < 1)
    (hc : ‖a-1‖*‖c‖ ≤ r) (hb : ‖b‖ ≤ r) :
    Measure.map (fun x => a*x+b) (ballLaw c r hr) = ballLaw c r hr := by
  have norm := unit_close ha
  have ne : a ≠ 0 := fun e => one_ne_zero (norm.symm.trans (e ▸ norm_zero))
  rw [ballLaw_map c b ne hr]
  apply ballLaw_eq
  rw [norm,one_mul]
  symm
  apply IsUltrametricDist.closedBall_eq_of_mem
  rw [mem_closedBall,dist_eq_norm,show a*c+b-c = (a-1)*c+b by ring]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ hb)
  rwa [norm_mul]

theorem ballLaw_shift (hr : 0 < r) (hb : ‖b‖ ≤ r) :
    Measure.map (fun x => x+b) (ballLaw c r hr) = ballLaw c r hr := by
  simpa only [one_mul] using ballLaw_small_motion (a := (1 : K)) (c := c)
    hr (by simp) (by simp [hr.le]) hb

theorem ballLaw_round {x y : K} (he : 0 < e) (he' : e < 1) (nz : x ≠ 0)
    (near : ‖y-x‖ ≤ e*‖x‖) :
    (ballLaw 1 e he).map (fun z => x*z) = (ballLaw 1 e he).map (fun z => y*z) := by
  have hx := norm_pos_iff.mpr nz
  have small : ‖y/x-1‖ ≤ e := by
    rw [div_sub_one nz, norm_div,div_le_iff₀ hx]
    exact near
  have m := unit_close (small.trans_lt he')
  rw [norm_div,div_eq_iff hx.ne',one_mul] at m
  have hy := norm_pos_iff.mp (show 0 < ‖y‖ from hx.trans_eq m.symm)
  have eq (a : K) (h : a ≠ 0) :
      (ballLaw 1 e he).map (fun z => a*z) =
        ballLaw a (‖a‖*e) (mul_pos (norm_pos_iff.mpr h) he) := by
    simpa using ballLaw_map 1 0 h he
  rw [eq x nz,eq y hy]
  apply ballLaw_eq
  rw [m]
  exact IsUltrametricDist.closedBall_eq_of_mem (by rwa [mem_closedBall,dist_eq_norm,mul_comm])

#print axioms ballLaw_uniform
#print axioms ballLaw_map
#print axioms ballLaw_small_motion
#print axioms ballLaw_round
end ConcreteF.TriEnergy.Residual
