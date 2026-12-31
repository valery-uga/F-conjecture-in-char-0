import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FunProp

/-!
# Normalized disks for the archimedean coordinate

The normalization is defined on the entire complex plane. Its mass is
one for every positive radius.
-/

open MeasureTheory Metric Set Filter
open scoped ENNReal
noncomputable section
namespace ConcreteF.TriEnergy.Residual

def discLaw (c : ℂ) (r : ℝ) : Measure ℂ :=
  (volume (closedBall c r))⁻¹ • volume.restrict (closedBall c r)

theorem discLaw_probability (c : ℂ) {r : ℝ} (hr : 0 < r) :
    IsProbabilityMeasure (discLaw c r) := by
  constructor
  rw [discLaw, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (measure_closedBall_pos volume c hr).ne'
    (isCompact_closedBall c r).measure_ne_top

theorem discLaw_supported (c : ℂ) (r : ℝ) : ∀ᵐ z ∂discLaw c r, z ∈ closedBall c r := by
  rw [ae_iff, discLaw, Measure.smul_apply, smul_eq_mul]
  change _ * (volume.restrict (closedBall c r)) (closedBall c r)ᶜ = 0
  rw [Measure.restrict_apply (measurableSet_closedBall.compl)]
  simp

theorem discLaw_apply (c : ℂ) (r : ℝ) {S : Set ℂ} (h : MeasurableSet S) :
    discLaw c r S = volume (S ∩ closedBall c r) / volume (closedBall c r) := by
  rw [discLaw, Measure.smul_apply, Measure.restrict_apply h,smul_eq_mul,div_eq_mul_inv,mul_comm]

theorem discLaw_real (c : ℂ) (r : ℝ) {S : Set ℂ} (h : MeasurableSet S) :
    (discLaw c r).real S = volume.real (S ∩ closedBall c r) / volume.real (closedBall c r) := by
  rw [Measure.real_def, discLaw_apply _ _ h, ENNReal.toReal_div]
  rfl

theorem discLaw_integral (c : ℂ) (r : ℝ) (f : ℂ → ℝ) :
    (∫ z, f z ∂discLaw c r) =
      (∫ z in closedBall c r, f z) / volume.real (closedBall c r) := by
  rw [discLaw, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, div_eq_mul_inv, mul_comm]
  rfl

theorem discVolume (c : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (closedBall c r) = r^2 * volume.real (closedBall (0 : ℂ) 1) := by
  unfold Measure.real
  rw [Measure.addHaar_closedBall' volume c hr, Complex.finrank_real_complex, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sq_nonneg _)]

theorem discVolume_unit : 0 < volume.real (closedBall (0 : ℂ) 1) :=
  ENNReal.toReal_pos (measure_closedBall_pos volume _ one_pos).ne'
    (isCompact_closedBall _ _).measure_ne_top

theorem discLaw_small (c : ℂ) {r δ : ℝ} (hr : 0 < r) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    (discLaw c r).real {z | ‖z‖ ≤ δ*r} ≤ δ := by
  have e : {z : ℂ | ‖z‖ ≤ δ*r} = closedBall 0 (δ*r) := by
    ext z
    simp [mem_closedBall]
  rw [e,discLaw_real _ _ measurableSet_closedBall]
  have q := discVolume_unit
  have m := measureReal_mono (μ := (volume : Measure ℂ))
    (inter_subset_left (s := closedBall 0 (δ*r)) (t := closedBall c r))
    ((isCompact_closedBall _ _).measure_ne_top)
  refine (div_le_div_of_nonneg_right m measureReal_nonneg).trans ?_
  rw [discVolume _ (mul_nonneg h0 hr.le),discVolume _ hr.le, mul_pow,
    div_le_iff₀ (by positivity)]
  have le : δ^2 ≤ δ := by nlinarith
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right le (by positivity)

private theorem disc_preimage {a : ℂ} (ha : a ≠ 0) (b c : ℂ) (r : ℝ) :
    (fun z => a*z+b) ⁻¹' closedBall (a*c+b) (‖a‖*r) = closedBall c r := by
  ext z
  simp only [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm,
    add_sub_add_right_eq_sub, ← mul_sub, norm_mul]
  exact mul_le_mul_iff_right₀ (norm_pos_iff.mpr ha)

private theorem transformed_haar {a : ℂ} (ha : a ≠ 0) (b : ℂ) :
    Measure.IsAddHaarMeasure ((volume : Measure ℂ).map (fun z => a*z+b)) := by
  let L := LinearEquiv.smulOfUnit (M := ℂ) (Units.mk0 a ha)
  have m : Measurable L := L.continuous_of_finiteDimensional.measurable
  let μ := (volume : Measure ℂ).map L
  have p : Measure.IsAddHaarMeasure μ := inferInstanceAs
      (Measure.IsAddHaarMeasure ((volume : Measure ℂ).map L))
  have t := measurePreserving_add_right μ b
  have e : (volume : Measure ℂ).map (fun z => a*z+b) = μ := by
    rw [← t.map_eq]
    unfold μ
    rw [Measure.map_map t.measurable m]
    rfl
  rw [e]
  exact p

theorem discLaw_map (c b : ℂ) {a : ℂ} {r : ℝ} (ha : a ≠ 0) (hr : 0 < r) :
    Measure.map (fun z => a*z+b) (discLaw c r) = discLaw (a*c+b) (‖a‖*r) := by
  let F := fun z : ℂ => a*z+b
  let D := closedBall c r
  let R := ‖a‖*r
  let D' := closedBall (a*c+b) R
  have rpos : 0 < R := mul_pos (norm_pos_iff.mpr ha) hr
  let K : TopologicalSpace.PositiveCompacts ℂ :=
    ⟨⟨D', isCompact_closedBall _ _⟩,
      ⟨_,mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ rpos)⟩⟩
  have pre : F ⁻¹' D' = D := disc_preimage ha b c r
  have hm : Measurable F := by unfold F; fun_prop
  have A : Measure.IsAddHaarMeasure ((volume : Measure ℂ).map F) := transformed_haar ha b
  have push : (volume : Measure ℂ).map F =
      volume D • Measure.addHaarMeasure K := by
    have p : (volume.map F) D' = volume D := by
      rw [Measure.map_apply hm measurableSet_closedBall,pre]
    exact (Measure.addHaarMeasure_unique (volume.map F) K).trans
      (congrArg (fun x : ℝ≥0∞ => x • Measure.addHaarMeasure K) p)
  have vol : (volume : Measure ℂ) = volume D' • Measure.addHaarMeasure K :=
    Measure.addHaarMeasure_unique volume K
  have a0 : volume D ≠ 0 := (measure_closedBall_pos volume _ hr).ne'
  have a1 : volume D ≠ ⊤ := (isCompact_closedBall _ _).measure_ne_top
  have b0 : volume D' ≠ 0 := (measure_closedBall_pos volume _ rpos).ne'
  have b1 : volume D' ≠ ⊤ := (isCompact_closedBall _ _).measure_ne_top
  ext S hS
  change (discLaw c r).map F S = _
  rw [Measure.map_apply hm hS, discLaw_apply _ _ (hm hS), discLaw_apply _ _ hS]
  change volume (F ⁻¹' S ∩ D) / volume D = volume (S ∩ D') / volume D'
  have a2 : volume (F ⁻¹' S ∩ D) = volume D * Measure.addHaarMeasure K (S ∩ D') := by
    calc
      _ = (volume.map F) (S ∩ D') := by
        rw [Measure.map_apply hm (hS.inter measurableSet_closedBall),preimage_inter,pre]
      _ = _ := by rw [push, Measure.smul_apply, smul_eq_mul]
  have b2 : volume (S ∩ D') = volume D' * Measure.addHaarMeasure K (S ∩ D') :=
    congrArg (fun μ : Measure ℂ => μ (S ∩ D')) vol
  rw [a2,b2,mul_comm (volume D),mul_comm (volume D'),ENNReal.mul_div_cancel_right a0 a1,
    ENNReal.mul_div_cancel_right b0 b1]



private theorem common_part {X : Type*} [MeasurableSpace X]
    {μ ν μ₀ : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (le : μ₀ ≤ μ) (le' : μ₀ ≤ ν)
    {f : X → ℝ} (hf : Measurable f) (hb : ∀ z, |f z| ≤ 1) :
    |(∫ z, f z ∂μ) - (∫ z, f z ∂ν)| ≤ 2*(1 - μ₀.real univ) := by
  let _ : IsFiniteMeasure μ₀ := ⟨lt_of_le_of_lt (le _) (measure_lt_top μ _)⟩
  have fin (η : Measure X) [IsFiniteMeasure η] : Integrable f η :=
    Integrable.of_bound hf.aestronglyMeasurable 1 (Eventually.of_forall fun z => by
      simpa only [Real.norm_eq_abs] using hb z)
  have one (η : Measure X) [IsProbabilityMeasure η] (lt : μ₀ ≤ η) :
      |(∫ z, f z ∂η) - (∫ z, f z ∂μ₀)| ≤ 1 - μ₀.real univ := by
    have a := integral_mono_measure lt
      (f := fun z => 1 + f z)
      (Eventually.of_forall fun z => by change 0 ≤ 1 + f z; linarith only [(abs_le.mp (hb z)).1])
      ((integrable_const (1:ℝ)).add (fin η))
    have b := integral_mono_measure lt
      (f := fun z => 1 - f z)
      (Eventually.of_forall fun z => by change 0 ≤ 1 - f z; linarith only [(abs_le.mp (hb z)).2])
      ((integrable_const (1:ℝ)).sub (fin η))
    rw [integral_add (integrable_const _) (fin μ₀),integral_add (integrable_const _) (fin η)] at a
    rw [integral_sub (integrable_const _) (fin μ₀),integral_sub (integrable_const _) (fin η)] at b
    simp [integral_const,smul_eq_mul] at a b
    exact abs_le.mpr ⟨by linarith only [a],by linarith only [b]⟩
  have z := one μ le
  have w := one ν le'
  exact (abs_sub_le (∫ z, f z ∂μ) (∫ z, f z ∂μ₀) (∫ z, f z ∂ν)).trans <| by
    rw [abs_sub_comm (∫ z, f z ∂μ₀) (∫ z, f z ∂ν),two_mul]
    exact add_le_add z w

private theorem discPart_le {c u : ℂ} {r s R : ℝ}
    (hr : 0 ≤ r) (le : r ≤ R) (inside : closedBall u s ⊆ closedBall c r) :
    (volume (closedBall u R))⁻¹ • volume.restrict (closedBall u s) ≤ discLaw c r := by
  have mono : volume (closedBall c r) ≤ volume (closedBall u R) := by
    rw [Measure.addHaar_closedBall' volume c hr, Measure.addHaar_closedBall' volume u (hr.trans le)]
    gcongr
  intro t
  rw [discLaw,Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul]
  exact mul_le_mul (ENNReal.inv_le_inv.mpr mono) (Measure.restrict_mono inside le_rfl _) (by simp) (by simp)

private theorem disc_overlap {δ : ℝ} (h : 0 ≤ δ) :
    1-6*δ ≤ (1-2*δ)^2 / (1+δ)^2 := by
  rw [le_div_iff₀ (by positivity : 0 < (1+δ)^2)]
  nlinarith [sq_nonneg δ,pow_nonneg h 3]

theorem discLaw_close {c c' : ℂ} {r r' δ : ℝ}
    (hr : 0 < r) (hr' : 0 < r') (hd : 0 < δ) (hd' : δ < 1/10)
    (hc : ‖c-c'‖ ≤ δ*r) (dr : |r-r'| ≤ δ*r)
    {f : ℂ → ℝ} (hf : Measurable f) (hb : ∀ z, |f z| ≤ 1) :
    |(∫ z, f z ∂discLaw c r) - (∫ z, f z ∂discLaw c' r')| ≤ 12*δ := by
  let _ := discLaw_probability c hr
  let _ := discLaw_probability c' hr'
  let R := (1+δ)*r
  let s := (1-2*δ)*r
  have hR : 0 < R := by unfold R; positivity
  have hs : 0 ≤ s := mul_nonneg (by linarith) hr.le
  have dd := abs_le.mp dr
  have hδr : 0 ≤ δ*r := by positivity
  have ir : closedBall c s ⊆ closedBall c r := closedBall_subset_closedBall (by
    unfold s; linarith)
  have ir' : closedBall c s ⊆ closedBall c' r' := by
    intro z hz
    apply mem_closedBall.mpr
    apply le_trans (dist_triangle z c c')
    rw [dist_eq_norm c c']
    have ht := mem_closedBall.mp hz
    unfold s at ht
    linarith
  have ll := discPart_le hr.le (show r ≤ R by unfold R; linarith) ir
  have ll' := discPart_le hr'.le (show r' ≤ R by unfold R; linarith) ir'
  refine (common_part ll ll' hf hb).trans ?_
  rw [Measure.real_def,Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul,
    ENNReal.toReal_mul,ENNReal.toReal_inv]
  change 2*(1 - (volume.real (closedBall c R))⁻¹ * volume.real (closedBall c s)) ≤ 12*δ
  rw [discVolume c hR.le, discVolume c hs]
  have eq : (R^2 * volume.real (closedBall (0:ℂ) 1))⁻¹ * (s^2 * volume.real (closedBall (0:ℂ) 1)) =
      (1-2*δ)^2 / (1+δ)^2 := by
    have pos := discVolume_unit
    unfold R s
    field_simp
  rw [eq]
  linarith [disc_overlap hd.le]

/-! ## Applying the disk estimate to the two local multiplications -/

theorem discLaw_near_one {c y : ℂ} {r a : ℝ} (hr : 0 < r)
    (ha : 0 < a) (ha' : a < 1/10)
    (hy : ‖y-1‖ * (‖c‖+r) ≤ a*r)
    {f : ℂ → ℝ} (hf : Measurable f) (hb : ∀ z, |f z| ≤ 1) :
    |(∫ z, f z ∂discLaw c r) - (∫ z, f z ∂(discLaw c r).map (fun x => y*x))| ≤ 12*a := by
  have l : ‖y-1‖ ≤ a := by
    apply le_of_mul_le_mul_right _ hr
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) (norm_nonneg _)).trans hy
  have ny : y ≠ 0 := by
    intro h; rw [h,zero_sub,norm_neg,norm_one] at l; linarith
  have e := discLaw_map c 0 ny hr
  simp only [add_zero] at e
  rw [e]
  apply discLaw_close hr (mul_pos (norm_pos_iff.mpr ny) hr) ha ha' _ _ hf hb
  · rw [norm_sub_rev,←sub_one_mul,norm_mul]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hr.le) (norm_nonneg _)).trans hy
  · have m : |‖y‖-1| ≤ a := by
      simpa only [norm_one] using (abs_norm_sub_norm_le y 1).trans l
    rw [abs_sub_comm,←sub_one_mul,abs_mul,abs_of_pos hr]
    exact mul_le_mul_of_nonneg_right m hr.le

theorem discLaw_two_factors {x y : ℂ} {e a : ℝ} (he : 0 < e) (he' : e ≤ 1)
    (ha : 0 < a) (ha' : a < 1/10)
    (hx : x ≠ 0) (hy : y ≠ 0) (diff : ‖x-y‖ ≤ a*e*‖x‖)
    {f : ℂ → ℝ} (hf : Measurable f) (hb : ∀ z, |f z| ≤ 1) :
    |(∫ z, f z ∂(discLaw 1 e).map (fun u => x*u)) -
      (∫ z, f z ∂(discLaw 1 e).map (fun u => y*u))| ≤ 12*a := by
  have a1 := discLaw_map 1 0 hx he
  have a2 := discLaw_map 1 0 hy he
  simp only [add_zero, mul_one] at a1 a2
  rw [a1,a2]
  apply discLaw_close (mul_pos (norm_pos_iff.mpr hx) he)
    (mul_pos (norm_pos_iff.mpr hy) he) ha ha' _ _ hf hb
  · exact diff.trans_eq (by ring)
  · rw [← sub_mul, abs_mul,abs_of_pos he]
    refine (mul_le_mul_of_nonneg_right ((abs_norm_sub_norm_le x y).trans diff) he.le).trans ?_
    calc
      _ ≤ a * e * ‖x‖ * 1 := mul_le_mul_of_nonneg_left he' (by positivity)
      _ = _ := by ring

/-! ## Explicit finite lattice representatives -/

def discPoint (mesh : ℝ) (ij : ℤ × ℤ) : ℂ :=
  ((ij.1 : ℝ)*mesh : ℝ) + ((ij.2 : ℝ)*mesh : ℝ)*Complex.I

def discIndex (mesh : ℝ) (z : ℂ) : ℤ × ℤ :=
  (⌊z.re/mesh⌋, ⌊z.im/mesh⌋)

def discRound (mesh : ℝ) (z : ℂ) : ℂ :=
  let v := discPoint mesh (discIndex mesh z)
  if v = 0 then 1 else v

def discGrid (mesh : ℝ) (N : ℕ) : Finset ℂ :=
  let I := Finset.Icc (-(N:ℤ)) (N:ℤ)
  insert 1 (((I ×ˢ I).image (discPoint mesh)).erase 0)

theorem discGrid_nonzero (mesh : ℝ) (N : ℕ) {x : ℂ} (hx : x ∈ discGrid mesh N) : x ≠ 0 := by
  rcases Finset.mem_insert.mp hx with rfl|h
  · exact one_ne_zero
  exact (Finset.mem_erase.mp h).1

theorem discRound_nonzero (mesh : ℝ) (z : ℂ) : discRound mesh z ≠ 0 := by
  unfold discRound; dsimp only; split
  · exact one_ne_zero
  exact ‹_›

private theorem coord_mem {x mesh : ℝ} {N : ℕ} (hm : 0 < mesh) (h : |x| ≤ N*mesh) :
    ⌊x/mesh⌋ ∈ Finset.Icc (-(N:ℤ)) (N:ℤ) := by
  have hz := abs_le.mp h
  refine Finset.mem_Icc.mpr ⟨Int.le_floor.mpr ?_,?_⟩
  · rw [le_div_iff₀ hm]
    simpa using hz.1
  have g := (Int.floor_le (x/mesh)).trans ((div_le_iff₀ hm).mpr hz.2)
  exact_mod_cast g

theorem discRound_mem {mesh : ℝ} {N : ℕ} (hm : 0 < mesh) {z : ℂ} (bound : ‖z‖ ≤ N*mesh) :
    discRound mesh z ∈ discGrid mesh N := by
  unfold discRound discGrid
  dsimp only
  split
  · apply Finset.mem_insert_self
  next h =>
    refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h, Finset.mem_image.mpr ?_⟩)
    exact ⟨discIndex mesh z,Finset.mem_product.mpr
      ⟨coord_mem hm ((Complex.abs_re_le_norm z).trans bound),
       coord_mem hm ((Complex.abs_im_le_norm z).trans bound)⟩,rfl⟩

private theorem coord_error (x : ℝ) {mesh : ℝ} (hm : 0 < mesh) :
    |x-⌊x/mesh⌋*mesh| < mesh := by
  have le := (le_div_iff₀ hm).mp (Int.floor_le (x/mesh))
  have lt := (div_lt_iff₀ hm).mp (Int.lt_floor_add_one (x/mesh))
  rw [abs_of_nonneg (sub_nonneg.mpr le)]
  linarith

theorem discPoint_error {mesh : ℝ} (hm : 0 < mesh) (z : ℂ) :
    ‖z-discPoint mesh (discIndex mesh z)‖ < 2*mesh := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
  simp [discPoint,discIndex, two_mul]
  exact add_lt_add (coord_error z.re hm) (coord_error z.im hm)

theorem discRound_error {mesh : ℝ} (hm : 0 < mesh) {z : ℂ} (large : 2*mesh ≤ ‖z‖) :
    ‖z-discRound mesh z‖ < 2*mesh := by
  have h := discPoint_error hm z
  have ne : discPoint mesh (discIndex mesh z) ≠ 0 := fun v => by
    rw [v,sub_zero] at h
    exact h.not_ge large
  simpa only [discRound,if_neg ne] using h

theorem discRound_measurable (mesh : ℝ) : Measurable (discRound mesh) := by
  have a : Measurable (discIndex mesh) := by
    have mf : Measurable (fun x : ℝ => ⌊x⌋) := (show Monotone (fun x : ℝ => ⌊x⌋) from Int.floor_mono).measurable
    exact (mf.comp ((Complex.continuous_re.div_const mesh).measurable)).prodMk
      (mf.comp ((Complex.continuous_im.div_const mesh).measurable))
  let f : ℤ × ℤ → ℂ := fun i => if discPoint mesh i = 0 then 1 else discPoint mesh i
  exact (measurable_of_countable f).comp a


/-! ## Uniform radius and support choices -/

def discMesh (a e b : ℝ) := a*e*b/10

def discSize (a e b bound : ℝ) := 1 + ⌈bound/discMesh a e b⌉₊

theorem discMesh_pos {a e b : ℝ} (ha : 0 < a) (he : 0 < e) (hb : 0 < b) :
    0 < discMesh a e b := by
  unfold discMesh
  positivity

theorem discSize_bound {a e b : ℝ} (ha : 0 < a) (he : 0 < e) (hb : 0 < b)
    {bound : ℝ} :
    bound ≤ (discSize a e b bound : ℝ)*discMesh a e b := by
  apply (div_le_iff₀ (discMesh_pos ha he hb)).mp
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_add_left _ _))

theorem discLaw_round {a e b : ℝ} (ha : 0 < a) (ha' : a < 1/10)
    (he : 0 < e) (he' : e ≤ 1) (hb : 0 < b) {x : ℂ} (hx : b ≤ ‖x‖)
    {f : ℂ → ℝ} (hf : Measurable f) (unit : ∀ z, |f z| ≤ 1) :
    |(∫ z, f z ∂(discLaw 1 e).map (fun u => x*u)) -
      (∫ z, f z ∂(discLaw 1 e).map (fun u => discRound (discMesh a e b) x*u))| ≤ 12*a := by
  have hm : 2*discMesh a e b ≤ a*e*‖x‖ := by
    unfold discMesh
    exact le_trans (by linarith [show 0 < a*e*b by positivity] :
      2*(a*e*b/10) ≤ a*e*b) (mul_le_mul_of_nonneg_left hx (by positivity))
  have h0 : a*e*‖x‖ ≤ ‖x‖ :=
    mul_le_of_le_one_left (norm_nonneg _) (le_trans (mul_le_of_le_one_right ha.le he')
      (by linarith))
  apply discLaw_two_factors he he' ha ha' (norm_pos_iff.mp (hb.trans_le hx))
    (discRound_nonzero _ _) _ hf unit
  exact (discRound_error (discMesh_pos ha he hb) (hm.trans h0)).le.trans hm

theorem discLaw_near_one_uniform {a e B m r : ℝ} {c y : ℂ} (ha : 0 < a)
    (ha' : a < 1/10) (hB : ‖c‖ ≤ B) (hm : 0 < m) (hr : m ≤ r)
    (he : e ≤ a*m/(B+m)) (hy : ‖y-1‖ ≤ e)
    {f : ℂ → ℝ} (hf : Measurable f) (unit : ∀ z, |f z| ≤ 1) :
    |(∫ z, f z ∂discLaw c r) - (∫ z, f z ∂(discLaw c r).map (fun x => y*x))| ≤ 12*a := by
  have hB' := (norm_nonneg _).trans hB
  have hr' := hm.trans_le hr
  refine discLaw_near_one hr' ha ha' ?_ hf unit
  refine (mul_le_mul (hy.trans he) (add_le_add hB (le_refl _)) (by positivity)
    (by positivity)).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ a*B)]

#print axioms discLaw_probability
#print axioms discLaw_map
#print axioms discLaw_small
#print axioms discLaw_close
#print axioms discLaw_near_one_uniform
#print axioms discRound_measurable
#print axioms discLaw_round

#print axioms discLaw_supported
#print axioms discRound_mem
end ConcreteF.TriEnergy.Residual

