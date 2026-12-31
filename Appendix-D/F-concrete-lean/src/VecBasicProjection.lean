import VecBasicConvolution

/-!
# Weighted projection estimates for Note I, Section 2

We allow zero weights and a separately chosen motion in each component.
The loss is paid in the weighted norm once for all these choices.
-/
open scoped Classical BigOperators
open ConcreteF.Final
noncomputable section
namespace ConcreteF.TriEnergy.Common

variable {k : Type*} [Field k] (T : Table k)
variable {A B I : Type*} [Fintype A] [Fintype B] [Fintype I]

section Single
variable {S : Finset (Posn k)} {f z : T.Point → ℝ}

def Minimum (S : Finset (Posn k)) (f z : T.Point → ℝ) : Prop :=
  ∀ q : ↥S → ℝ, IsLaw q →
    sqNorm T (avgShift T q Subtype.val f - z) ≤
      sqNorm T (avgShift T q Subtype.val f) - sqNorm T z

theorem make_minimum (one : 1 ∈ S) (hf : FiniteVec T f) :
    ∃ p : ↥S → ℝ, IsLaw p ∧ Minimum T S f (avgShift T p Subtype.val f) := by
  have : Nonempty ↥S := ⟨⟨1,one⟩⟩
  exact vector_minimum T (fun a : ↥S => shift T a.val f) (fun _ => hf.shift _)

theorem Minimum.project {T : Table k} {S : Finset (Posn k)} {f z : T.Point → ℝ}
    (h : Minimum T S f z) {q : A → ℝ} (hq : IsLaw q) (s : A → Posn k)
    (hs : ∀ a, s a ∈ S) :
    sqNorm T (avgShift T q s f - z) ≤ sqNorm T (avgShift T q s f) - sqNorm T z := by
  have u := h _ (Tree.transfer_law hq (fun a => (⟨s a,hs a⟩ : ↥S)))
  rwa [avg_transfer] at u

theorem shift_avg (g : Posn k) (p : A → ℝ) (s : A → Posn k) (f : T.Point → ℝ) :
    shift T g (avgShift T p s f) = avgShift T p (fun a => g*s a) f := by
  simp only [avgShift,shift_mix,shift_mul]

theorem shift_avg_conj (g : Posn k) (p : A → ℝ) (s : A → Posn k) (f : T.Point → ℝ) :
    shift T g (avgShift T p s f) =
      avgShift T p (fun a => g*s a*g⁻¹) (shift T g f) := by
  rw [shift_avg]
  unfold avgShift
  refine congrArg (mix T p) (funext fun a => ?_)
  rw [← shift_mul, inv_mul_cancel_right]

theorem conjugate_error {p : A → ℝ} (hp : IsLaw p) (s : A → Posn k)
    (hf : FiniteVec T f) (g : Posn k) :
    rootNorm T (shift T g (avgShift T p s f) - avgShift T p (fun a => g*s a*g⁻¹) f) ≤
      rootNorm T (shift T g f-f) := by
  rw [shift_avg_conj, ← avgShift_sub]
  exact rootNorm_mix_shift_le T hp _ ((hf.shift _).sub hf)

end Single

variable (w : I → ℝ) {b z x y : I → T.Point → ℝ} {e d B₀ : ℝ}

theorem minimum_square (hw : ∀ i, 0 ≤ w i)
    (proj : ∀ i, sqNorm T (x i-z i) ≤ sqNorm T (x i) - sqNorm T (z i)) :
    familySq T w (x-z) ≤ familySq T w x - familySq T w z := by
  unfold familySq wgt
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum (fun i _ => ?_)
  simpa only [Pi.sub_apply,mul_sub] using mul_le_mul_of_nonneg_left (proj i) (hw i)

theorem normal_cost (hw : ∀ i, 0 ≤ w i)
    (hb : ∀ i, FiniteVec T (b i)) (hz : ∀ i, FiniteVec T (z i))
    (hx : ∀ i, FiniteVec T (x i)) (hy : ∀ i, FiniteVec T (y i))
    (he : 0 ≤ e) (hd : 0 ≤ d) (size : familyNorm T w b ≤ B₀)
    (mb : ∀ i, sqNorm T (b i-z i) ≤ sqNorm T (b i) - sqNorm T (z i))
    (mx : ∀ i, sqNorm T (x i-z i) ≤ sqNorm T (x i) - sqNorm T (z i))
    (drop : familySq T w b ≤ familySq T w z + e^2)
    (same : familySq T w y = familySq T w b)
    (near : familyNorm T w (y-x) ≤ d) :
    familyNorm T w (y-b) ≤ e + Real.sqrt (e^2 + 2*B₀*d + d^2) + d := by
  have zclose : familyNorm T w (z-b) ≤ e := by
    rw [familyNorm_sub_comm]
    exact Real.sqrt_le_iff.mpr ⟨he,
      (minimum_square T w hw mb).trans (sub_le_iff_le_add'.mpr drop)⟩
  have xsize : familyNorm T w x ≤ familyNorm T w b + d := by
    have v := familyNorm_add_le T w hw (f := y) (g := x-y) hy (fun i => (hx i).sub (hy i))
    rw [add_sub_cancel, familyNorm_sub_comm] at v
    have yb : familyNorm T w y = familyNorm T w b := congrArg Real.sqrt same
    exact v.trans (add_le_add yb.le near)
  have xsq := pow_le_pow_left₀ (familyNorm_nn T w x) xsize 2
  rw [familyNorm_sq T w hw,add_sq,familyNorm_sq T w hw] at xsq
  have xclose : familyNorm T w (x-z) ≤ Real.sqrt (e^2 + 2*B₀*d + d^2) := by
    apply Real.sqrt_le_sqrt
    refine (minimum_square T w hw mx).trans ?_
    linarith only [xsq, drop, mul_le_mul_of_nonneg_right size hd]
  linarith only [familyNorm_triangle T w hw hy hx hb,
    familyNorm_triangle T w hw hx hz hb, near, zclose,xclose]

theorem normal_cost_small (e : ℝ) (he : 0 < e) (he1 : e ≤ 1) :
    e + Real.sqrt (e^2 + 2*2*e^2 + (e^2)^2) + e^2 ≤ 5*e := by
  have q : e^2 ≤ e := by nlinarith
  have vv : Real.sqrt (e^2 + 2*2*e^2 + (e^2)^2) ≤ 3*e := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by linarith only [pow_le_pow_left₀ (sq_nonneg e) q 2,sq_nonneg e]⟩
  linarith only [q,vv]

/-- Passing from a simultaneous estimate for one arbitrary choice per
component to the weighted bound on the coordinatewise maxima. -/
theorem maxima (hw : ∀ i, 0 ≤ w i) (b : I → T.Point → ℝ)
    (Y : I → Finset (Posn k))
    (control : ∀ a : I → Posn k, (∀ i, a i ∈ insert 1 (Y i)) →
      familyNorm T w (fun i => shift T (a i) (b i) - b i) ≤ e) :
    ∃ r : I → ℝ, wgt w (fun i => (r i)^2) ≤ e^2 ∧
      ∀ i, ∀ a ∈ Y i, rootNorm T (shift T a (b i) - b i) ≤ r i := by
  let drift (i : I) (a : Posn k) := rootNorm T (shift T a (b i)-b i)
  choose a mem high using fun i =>
    (insert 1 (Y i)).exists_max_image (drift i) (Finset.insert_nonempty _ _)
  refine ⟨fun i => drift i (a i),?_,fun i g h => high i g (Finset.mem_insert_of_mem h)⟩
  have z := pow_le_pow_left₀ (familyNorm_nn T w _) (control a mem) 2
  rw [familyNorm_sq T w hw] at z
  simpa only [drift, rootNorm_sq, familySq] using z

theorem norm_of_rates (hw : ∀ i, 0 ≤ w i) (x : I → T.Point → ℝ)
    (r : I → ℝ) (hd : 0 ≤ d) (lim : wgt w (fun i => (r i)^2) ≤ d^2)
    (rate : ∀ i, rootNorm T (x i) ≤ |r i|) : familyNorm T w x ≤ d := by
  refine Real.sqrt_le_iff.mpr ⟨hd,le_trans ?_ lim⟩
  apply wgt_mono hw
  intro i
  simpa only [rootNorm_sq, sq_abs] using pow_le_pow_left₀ (rootNorm_nn _ _) (rate i) 2

#print axioms normal_cost
#print axioms maxima
end ConcreteF.TriEnergy.Common
