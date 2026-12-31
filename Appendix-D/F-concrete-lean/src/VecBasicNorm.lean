import VecBasic

/-!
# Cauchy--Schwarz, the triangle inequality and contraction estimates

The elementary quadratic argument does not require nonzero weights.
The norm of a function with support on zero-weight rows may vanish.
-/
open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.Motions
noncomputable section
namespace ConcreteF.TriEnergy

/-- The coefficient inequality of a nonnegative quadratic polynomial.
The possibility of a zero leading coefficient matters for table weights. -/
theorem quadCS {A B C : ℝ} (ha : 0 ≤ A) (hc : 0 ≤ C)
    (pos : ∀ t : ℝ, 0 ≤ A + t^2 * C - 2 * (t * B)) :
    |B| ≤ Real.sqrt A * Real.sqrt C := by
  rw [← Real.sqrt_mul ha]
  apply (Real.le_sqrt (abs_nonneg _) (mul_nonneg ha hc)).mpr
  rw [sq_abs]
  by_cases c : C = 0
  · by_cases b : B = 0
    · simp [b,c]
    have e : (A+1)/B * B = A+1 := div_mul_cancel₀ _ b
    have q := pos ((A+1)/B)
    rw [e,c] at q
    linarith
  have e : B/C * C = B := div_mul_cancel₀ _ c
  have q := mul_nonneg (pos (B/C)) hc
  rw [show (B/C)^2*C = B/C * B by rw [sq,mul_assoc,e]] at q
  linarith only [q, show B/C * B * C = B^2 by rw [mul_right_comm,e,sq]]

variable {k : Type*} [Field k] (T : Table k) {f g : T.Point → ℝ}

theorem sqNorm_zero : sqNorm T 0 = 0 := by simp [sqNorm]
theorem rootNorm_zero : rootNorm T 0 = 0 := by rw [rootNorm, sqNorm_zero, Real.sqrt_zero]

theorem sqNorm_smul (r : ℝ) (f : T.Point → ℝ) : sqNorm T (r • f) = r^2 * sqNorm T f := by
  rw [← pair_self, pair_smul_left, pair_smul_right, pair_self, ← mul_assoc, sq]

theorem rootNorm_smul (r : ℝ) (f : T.Point → ℝ) :
    rootNorm T (r • f) = |r| * rootNorm T f := by
  rw [rootNorm, sqNorm_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, rootNorm]

theorem sqNorm_sub (hf : FiniteVec T f) (hg : FiniteVec T g) :
    sqNorm T (f-g) = sqNorm T f + sqNorm T g - 2*pair T f g := by
  rw [← pair_self, pair_sub_left T hf hg, pair_sub_right T f hf hg, pair_sub_right T g hf hg,
      pair_self, pair_self, pair_comm T g]
  ring

theorem sqNorm_add (hf : FiniteVec T f) (hg : FiniteVec T g) :
    sqNorm T (f+g) = sqNorm T f + sqNorm T g + 2*pair T f g := by
  rw [← pair_self, pair_add_left T hf hg, pair_add_right T f hf hg, pair_add_right T g hf hg,
      pair_self, pair_self, pair_comm T g]
  ring

theorem pair_le (hf : FiniteVec T f) (hg : FiniteVec T g) :
    |pair T f g| ≤ rootNorm T f * rootNorm T g := by
  apply quadCS (sqNorm_nn T f) (sqNorm_nn T g)
  intro t
  have z := sqNorm_nn T (f - t • g)
  rwa [sqNorm_sub T hf (hg.smul t), sqNorm_smul, pair_smul_right] at z

theorem rootNorm_add_le (hf : FiniteVec T f) (hg : FiniteVec T g) :
    rootNorm T (f+g) ≤ rootNorm T f + rootNorm T g := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨add_nonneg (rootNorm_nn T f) (rootNorm_nn T g),?_⟩
  rw [sqNorm_add T hf hg, add_sq, rootNorm_sq, rootNorm_sq]
  linarith only [(le_abs_self _).trans (pair_le T hf hg)]

theorem rootNorm_sub_le (hf : FiniteVec T f) (hg : FiniteVec T g) :
    rootNorm T (f-g) ≤ rootNorm T f + rootNorm T g := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨add_nonneg (rootNorm_nn T f) (rootNorm_nn T g),?_⟩
  rw [sqNorm_sub T hf hg, add_sq, rootNorm_sq, rootNorm_sq]
  linarith only [(neg_le_abs _).trans (pair_le T hf hg)]

theorem rootNorm_sub_comm (f g : T.Point → ℝ) :
    rootNorm T (f-g) = rootNorm T (g-f) := by
  rw [show f-g = (-1 : ℝ) • (g-f) by rw [neg_one_smul, neg_sub],
    rootNorm_smul, abs_neg, abs_one, one_mul]

theorem rootNorm_triangle {h : T.Point → ℝ} (hf : FiniteVec T f)
    (hg : FiniteVec T g) (hh : FiniteVec T h) :
    rootNorm T (f-h) ≤ rootNorm T (f-g) + rootNorm T (g-h) := by
  simpa only [sub_add_sub_cancel] using rootNorm_add_le T (hf.sub hg) (hg.sub hh)

theorem rootNorm_shift_sub (a : Posn k) (f g : T.Point → ℝ) :
    rootNorm T (shift T a f - shift T a g) = rootNorm T (f-g) :=
  rootNorm_shift T a (f-g)

theorem rootNorm_inv_sub (a : Posn k) (f : T.Point → ℝ) :
    rootNorm T (shift T a⁻¹ f - f) = rootNorm T (shift T a f - f) := by
  rw [← rootNorm_shift T a, shift_sub, ← shift_mul, mul_inv_cancel, shift_one, rootNorm_sub_comm]

theorem sqNorm_mono (hf : FiniteVec T f) (hg : FiniteVec T g)
    (le : ∀ i, |f i| ≤ |g i|) : sqNorm T f ≤ sqNorm T g :=
  Summable.tsum_le_tsum (fun i => mul_le_mul_of_nonneg_left (sq_le_sq.mpr (le i)) (vol_nn T i))
    hf.sq_summable hg.sq_summable

theorem rootNorm_mono (hf : FiniteVec T f) (hg : FiniteVec T g)
    (le : ∀ i, |f i| ≤ |g i|) : rootNorm T f ≤ rootNorm T g :=
  Real.sqrt_le_sqrt (sqNorm_mono T hf hg le)

theorem rootNorm_abs (f : T.Point → ℝ) : rootNorm T |f| = rootNorm T f := by
  simp only [rootNorm,sqNorm,Pi.abs_apply,sq_abs]

theorem rootNorm_abs_sub_le (hf : FiniteVec T f) (hg : FiniteVec T g) :
    rootNorm T (|f|-|g|) ≤ rootNorm T (f-g) :=
  rootNorm_mono T (hf.abs.sub hg.abs) (hf.sub hg) (fun i => abs_abs_sub_abs_le (f i) (g i))

theorem rootNorm_posPart_sub_le (hf : FiniteVec T f) (hg : FiniteVec T g) :
    rootNorm T (f⁺-g⁺) ≤ rootNorm T (f-g) := by
  apply rootNorm_mono T (hf.posPart.sub hg.posPart) (hf.sub hg)
  intro i
  exact abs_max_sub_max_le_abs (f i) (g i) 0

theorem rootNorm_min_one_sub_le (hf : FiniteVec T f) (hg : FiniteVec T g) :
    rootNorm T ((fun i => min (f i) 1) - (fun i => min (g i) 1)) ≤ rootNorm T (f-g) := by
  apply rootNorm_mono T (hf.min_one.sub hg.min_one) (hf.sub hg)
  intro i
  simp only [Pi.sub_apply]
  have eq (x : ℝ) : max (-x) (-1) = -min x 1 := by
    rcases le_total x 1 with h|h
    · rw [min_eq_left h, max_eq_left (neg_le_neg h)]
    · rw [min_eq_right h, max_eq_right (neg_le_neg h)]
  have q := abs_max_sub_max_le_abs (-f i) (-g i) (-1)
  rwa [eq,eq,neg_sub_neg,neg_sub_neg,abs_sub_comm,abs_sub_comm (g i)] at q

#print axioms pair_le
#print axioms rootNorm_triangle
end ConcreteF.TriEnergy
