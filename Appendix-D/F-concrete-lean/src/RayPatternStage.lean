import RayPatternTable
import RayMatrixPrefix
import RayLawSampler

/-! # A single finite stage of the two-ray construction, with explicit depth -/
open scoped Classical
open ConcreteF.Final ConcreteF.RayLaw ConcreteF.RayMatrix ConcreteF.Windows
open ConcreteF.RayInitial (Rows read clearOn)
open RationalSections.Compactness (Paint)
open ExplicitCurve (E P)
noncomputable section
namespace ConcreteF.RayPattern
set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

variable {u b : ℕ} {q : ℝ} {R : Law Ground}

structure Bundle (u b : ℕ) (q : ℝ) (R : Law Ground) where
  T : ℕ → Law Ground
  H : Law Ground
  Y : Law Ground
  Z : Law Ground
  V : Finset Ground
  Xi : Finset Ground
  hu : 256 ≤ u
  hq : q/256 = (u:ℝ)⁻¹
  hb : u ≤ b
  rsmall : ∀ r ∈ R.support, Cheap omegaK b r
  pre : Prefix omegaK (beforeZ (jump 2 b)) T H R (((u:ℝ)⁻¹)^10)
          (recordCount (4*u^20)) (u^20)
  sample : Sampler omegaK (beforeZ (jump 2 b)) (E (jump 3 b)) (jump 2 u) V Y Xi
            (q^2/2^24) ((((u:ℝ)⁻¹)^10)^2)
  xs : ∀ r ∈ Xi, r ≠ 0 ∧ Cheap omegaK (jump 8 b) r
  affine : AffineAt omegaK (jump 9 b) Z
  ym : ∀ r ∈ R.support, Scale Y ((((u:ℝ)⁻¹)^10)^2) r⁻¹
  zm : ∀ r ∈ R.support, Scale Z ((((u:ℝ)⁻¹)^10)^2) r
  card : 4*b ≤ V.card
  upper : V.card ≤ jump 12 b
  vsmall : ∀ v ∈ V, Cheap omegaK (jump 12 b) v
  ysmall : ∀ y ∈ Y.support, Cheap omegaK (jump 12 b) y
  zsmall : ∀ z ∈ Z.support, Cheap omegaK (jump 12 b) z

theorem pay_E {l m x : ℕ} (h : l < m) : E (jump l x) ≤ jump m x :=
  (E_le_jump 0 _).trans (jump_comp (by omega : 0 < m) h)

theorem pay_E_at {l m x y : ℕ} (h : l < m) (hy : y ≤ jump l x) :
    E y ≤ jump m x := (E.mono hy).trans (pay_E h)

theorem pay_four {l m x : ℕ} (hx : 100 ≤ x) (h : l < m) :
    jump l x + 4 ≤ jump m x := by
  have le := hx.trans ((jump l).grows x)
  have bound := Nat.mul_le_mul_right (jump l x) le
  have sqle : (jump l x)*(jump l x) ≤ P (jump l x) := by
    rw [← sq]
    exact Row.Sc.pow_le_P le (by decide)
  have cost := (P_le_jump 0 (jump l x)).trans (jump_comp (by omega : 0 < m) h)
  omega

theorem pay_pre (b : ℕ) : beforeZ (jump 2 b) ≤ jump 3 b := by
  change ExplicitCurve.H 0 ExplicitCurve.identity (jump 2 b) ≤ jump 3 b
  rw [←jump_eq]
  exact jump_comp (by decide) (by decide)

theorem pay_sample (b : ℕ) : samplerDepth (jump 3 b) ≤ jump 8 b :=
  pay_E_at (show 7 < 8 by decide) (pay_E_at (show 6 < 7 by decide)
    (pay_E_at (show 5 < 6 by decide) (pay_E_at (show 4 < 5 by decide)
      (pay_E (show 3 < 4 by decide)))))

theorem pay_z (b : ℕ) : E (E (jump 9 b)) ≤ jump 12 b :=
  pay_E_at (show 10 < 12 by decide) (pay_E (show 9 < 10 by decide))

theorem precision (hu : 256 ≤ u) (hb : u ≤ b) (l : ℕ) :
    (↑(jump l b) : ℝ)⁻¹ ≤ (((u:ℝ)⁻¹)^10)^2 := by
  have a := (small_parameters (by omega : 128 ≤ u)).1
  have z := a.trans ((P.mono hb).trans (P_le_jump l b))
  rw [precision_eq]
  exact inv_anti₀ (by positivity) (Nat.cast_le.mpr z)

theorem make_bundle (hu : 256 ≤ u) (hq : q/256 = (u:ℝ)⁻¹) (hb : u ≤ b)
    (hr : ∀ r ∈ R.support, Cheap omegaK b r) : Nonempty (Bundle u b q R) := by
  have hb₀ : 100 ≤ b := by omega
  have b₂ := (jump 2).grows b
  have b₃ := (jump 3).grows b
  have b₉ := (jump 9).grows b
  have ru : recordCount (4*u^20) ≤ jump 2 b :=
    (record_bound (by omega : 128 ≤ u)).trans ((E.mono hb).trans (E_le_jump 2 b))
  have lu : u^20 ≤ jump 2 b := (small_parameters (by omega : 128 ≤ u)).1.trans
    ((P.mono hb).trans (P_le_jump 2 b))
  obtain ⟨T,H,pre⟩ := make_prefix omegaK (hb₀.trans b₂) ru lu (precision hu hb 2)
    (R := R) (δ := ((u:ℝ)⁻¹)^10) (fun r h => (hr _ h).rise b₂)
  have cost : (↑(jump 3 b) : ℝ)⁻¹ ≤ q^2/2^24 := by
    have inv : (↑(jump 3 b) : ℝ)⁻¹ ≤ (P u : ℝ)⁻¹ :=
      inv_anti₀ (Nat.cast_pos.mpr (lt_of_lt_of_le (by omega) (P.grows u)))
        (Nat.cast_le.mpr ((P.mono hb).trans (P_le_jump 3 b)))
    have h : (1:ℝ) ≤ u := by exact_mod_cast (by omega : 1 ≤ u)
    exact inv.trans ((word_precision hu hq).trans
      (mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ h)))
  obtain ⟨V,Y,Xi,sample,card,upper,yd,xd,ym⟩ :=
    sampler omegaK (hb₀.trans b₃) (pay_pre b) (jump_le (by decide : 2 ≤ 3) hb)
      cost (precision hu hb 3)
  obtain ⟨Z,z⟩ := affine_at omegaK (hb₀.trans b₉)
  have sy := (pay_sample b).trans (jump_order (by decide : 8 ≤ 12) b)
  have vb : E (jump 3 b) ≤ jump 12 b := pay_E (by decide)
  refine ⟨⟨T,H,Y,Z,V,Xi,hu,hq,hb,hr,pre,sample,fun r x =>
    ⟨(xd r x).1,(xd r x).2.rise (pay_sample b)⟩,z,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro r x
    refine ym _ (inv_ne_zero (R.nz r x)) ?_
    have n := pay_four hb₀ (by decide : 2 < 3)
    have a := E.grows (jump 3 b)
    simpa only [one_div] using ((hr r x).inv.rise (show b+1 ≤ E (jump 3 b) by omega))
  · exact fun r x => z.scale (precision hu hb 9) (R.nz r x) ((hr r x).rise b₉)
  · exact (Nat.mul_le_mul_left 4 b₃).trans card
  · exact upper.trans ((P_le_jump 0 _).trans
      ((jump 0).mono (pay_E (show 3 < 4 by decide)) |>.trans
        (jump_comp (by decide : 0 < 12) (by decide : 4 < 12))))
  · exact fun v x => (sample.vsmall v x).rise vb
  · exact fun y x => (yd y x).rise sy
  · exact fun j x => opSet_mono _ (pay_z b) (z.small j x)

#print axioms make_bundle
end ConcreteF.RayPattern
