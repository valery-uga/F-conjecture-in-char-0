import VecClip

/-!
# Two centers

For a common change of center D' = T(a) D T(-a), the tested translations
are products D⁻¹D'. Each drift is required only for its own vector.
The tests can be translated by a common offset to avoid the exceptional
ratio. We keep the unshifted average for the quadratic estimate, so this
offset costs no additional error.
-/
open scoped Classical
open ConcreteF.Final
noncomputable section
namespace ConcreteF.TriEnergy

variable {k : Type*} [Field k] (T : Table k)
    {A : Type*} [Fintype A] {q : A → ℝ} {f g h b : T.Point → ℝ}
    {τ L u z : ℝ}

theorem pair_two_motions (x y : Posn k)
    (hf : FiniteVec T f) (hh : FiniteVec T h)
    (bf : rootNorm T f ≤ 1) (bh : rootNorm T h ≤ 1)
    (df : rootNorm T (shift T x f-f) ≤ u)
    (dh : rootNorm T (shift T y h-h) ≤ z) :
    pair T f h ≤ pair T f (shift T (x⁻¹*y) h) + u + z := by
  have a := (pair_le T ((hf.shift x).sub hf) (hh.shift y)).trans
    ((mul_le_of_le_one_right (rootNorm_nn _ _) ((rootNorm_shift T y h).trans_le bh)).trans df)
  have d := (pair_le T hf ((hh.shift y).sub hh)).trans
    ((mul_le_of_le_one_left (rootNorm_nn _ _) bf).trans dh)
  rw [pair_sub_left T (hf.shift x) hf] at a
  rw [pair_sub_right T _ (hh.shift y) hh] at d
  rw [shift_mul,← pair_shift_left]
  linarith only [(abs_le.mp a).1,(abs_le.mp d).1]

theorem avgShift_left_mul (q : A → ℝ) (s : A → Posn k) (c : Posn k) (h : T.Point → ℝ) :
    avgShift T q (fun a => c*s a) h = shift T c (avgShift T q s h) := by
  simp only [avgShift,shift_mix,shift_mul]

/-- The square root of the contribution from the second set of motions
arises by applying Cauchy–Schwarz after averaging. -/
theorem pair_two_average (hq : IsLaw q) (s x y : A → Posn k) (c : Posn k)
    (rel : ∀ a, (x a)⁻¹ * y a = c * s a)
    (hf : FiniteVec T f) (hh : FiniteVec T h)
    (bf : rootNorm T f ≤ 1) (bh : rootNorm T h ≤ 1)
    (df : ∀ a, rootNorm T (shift T (x a) f-f) ≤ u)
    (dh : ∀ a, rootNorm T (shift T (y a) h-h) ≤ z) :
    pair T f h ≤ rootNorm T (avgShift T q s h) + u + z := by
  let r := fun a => c * s a
  have step (a : A) :
      pair T f h -u-z ≤ pair T f (shift T (r a) h) := by
    have p := pair_two_motions T (x a) (y a) hf hh bf bh (df a) (dh a)
    rw [rel a] at p
    dsimp only [r]
    linarith only [p]
  have ag : pair T f h -u-z ≤ pair T f (avgShift T q r h) := by
    rw [avgShift,pair_mix_right T _ q (fun a => hh.shift (r a))]
    exact (hq.const _).symm.le.trans (wgt_mono hq.nn step)
  have p := (le_abs_self _).trans (pair_le T hf (finiteVec_avgShift T q r hh))
  have upper := (ag.trans p).trans (mul_le_of_le_one_left (rootNorm_nn T _) bf)
  dsimp only [r] at upper
  rw [avgShift_left_mul,rootNorm_shift] at upper
  linarith only [upper]

theorem clipped_norm (hg : FiniteVec T g) (hb : FiniteVec T b)
    (ng : 0 ≤ g) (nb : 0 ≤ b) (hL : 0 ≤ L) :
    rootNorm T (g-L • b)⁺ ≤ rootNorm T g := by
  refine rootNorm_mono T (hg.sub (hb.smul L)).posPart hg ?_
  intro i
  have pos : 0 ≤ (g-L • b)⁺ := posPart_nonneg _
  rw [abs_of_nonneg (show 0 ≤ (g-L • b)⁺ i from pos i),
      abs_of_nonneg (show 0 ≤ g i from ng i)]
  exact clip_le T ng nb hL i

theorem clip_avg_sq (hq : IsLaw q) (s : A → Posn k)
    (hg : FiniteVec T g) (ng : 0 ≤ g) (bg : rootNorm T g ≤ 1)
    (hL : 0 < L)
    (db : ∀ a, rootNorm T (shift T (s a) (avgShift T q s g)-avgShift T q s g) ≤ u) :
    sqNorm T (avgShift T q s (g-L • avgShift T q s g)⁺) ≤ L⁻¹ + u := by
  let b := avgShift T q s g
  let h := (g-L • b)⁺
  have hb : FiniteVec T b := finiteVec_avgShift T q s hg
  have nb : 0 ≤ b := avgShift_nn T hq s ng
  have hh : FiniteVec T h := (hg.sub (hb.smul L)).posPart
  have nh : 0 ≤ h := posPart_nonneg _
  have bh : rootNorm T h ≤ 1 := (clipped_norm T hg hb ng nb hL.le).trans bg
  have base : pair T h b ≤ L⁻¹ := by rw [pair_comm]; exact clip_pair_le T hb hg nb ng hL bg
  have hu : 0 ≤ u := by
    by_contra! hneg
    have hz : ∀ a, q a = 0 := fun a => False.elim
      ((rootNorm_nn T _).not_gt ((db a).trans_lt hneg))
    have ht := hq.total
    simp [hz] at ht
  have comp : pair T (avgShift T q s h) b ≤ L⁻¹+u := by
    have z := (pair_avgShift_diff T hq s hh hb db).trans (mul_le_of_le_one_left hu bh)
    linarith only [base,(abs_le.mp z).1]
  have sub : avgShift T q s h ≤ b :=
    avgShift_mono T hq s (clip_le T ng nb hL.le)
  have p := pair_nonneg T (avgShift_nn T hq s nh) (sub_nonneg.mpr sub)
  rw [pair_sub_right T _ hb (finiteVec_avgShift T q s hh),pair_self] at p
  exact (sub_nonneg.mp p).trans comp

/-- Equation (3) of Note I with the option of shifting all the support
positions by a fixed element c on the left. Take c=1 for the direct
version. -/
theorem two_centers (hq : IsLaw q) (s x y : A → Posn k) (c : Posn k)
    (rel : ∀ a, (x a)⁻¹ * y a = c * s a)
    (hf : FiniteVec T f) (hg : FiniteVec T g) (nf : 0 ≤ f) (ng : 0 ≤ g)
    (bf : rootNorm T f ≤ 1) (bg : rootNorm T g ≤ 1)
    (ht : 0 < τ) (hL : 0 < L)
    (df : ∀ a, rootNorm T (shift T (x a) f-f) ≤ u)
    (dg : ∀ a, rootNorm T (shift T (y a) g-g) ≤ u)
    (dy : ∀ a, rootNorm T (shift T (y a) (avgShift T q s g)-avgShift T q s g) ≤ u)
    (ds : ∀ a, rootNorm T (shift T (s a) (avgShift T q s g)-avgShift T q s g) ≤ u) :
    mass T.wt (clipEvent T f g (avgShift T q s g) τ L) ≤
      2/τ^2 * (Real.sqrt (L⁻¹ + u) + (2+L)*u) := by
  let b := avgShift T q s g
  let h := (g-L • b)⁺
  have hb : FiniteVec T b := finiteVec_avgShift T q s hg
  have nb : 0 ≤ b := avgShift_nn T hq s ng
  have hh : FiniteVec T h := (hg.sub (hb.smul L)).posPart
  have bh : rootNorm T h ≤ 1 := (clipped_norm T hg hb ng nb hL.le).trans bg
  have sq : rootNorm T (avgShift T q s h) ≤ Real.sqrt (L⁻¹ + u) :=
    Real.sqrt_le_sqrt (clip_avg_sq T hq s hg ng bg hL ds)
  have dh (a : A) : rootNorm T (shift T (y a) h-h) ≤ u+L*u :=
    clip_drift T hg hb hL.le _ (dg a) (dy a)
  apply (clip_pair_mass T hf nf ht hL).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (pair_two_average T hq s x y c rel hf hh bf bh df dh).trans
  linarith only [sq]

/-- The group identity needed for applying the preceding bound. -/
theorem change_center_ratio (S : k → Posn k) (D : k → Posn k)
    (add : ∀ x y, S (x+y) = S x*S y)
    (mul : ∀ r, r ≠ 0 → ∀ x, D r*S x = S (r*x)*D r)
    {a s : k} (ha : a ≠ 0) (hs : s+a ≠ 0) :
    let r := a / (s+a)
    (D r)⁻¹ * (S a * D r * S (-a)) = S s := by
  dsimp only
  have p := div_ne_zero ha hs
  have e : a + a/(s+a)*(-a) = a/(s+a)*s := by field_simp; ring
  rw [inv_mul_eq_iff_eq_mul, mul_assoc (S a), mul _ p, ← mul_assoc (S a),
     ← add, e, mul _ p]

/-- Application to a weighted finite list of translation parameters.
Only the ratios a/(t+s+a) in this list enter the dilation tests. -/
theorem two_centers_ratio (hq : IsLaw q) (S D : k → Posn k)
    (add : ∀ x y, S (x+y) = S x*S y)
    (mul : ∀ r, r ≠ 0 → ∀ x, D r*S x = S (r*x)*D r)
    (a t : k) (s : A → k) (ha : a ≠ 0) (hs : ∀ j, t+s j+a ≠ 0)
    (hf : FiniteVec T f) (hg : FiniteVec T g) (nf : 0 ≤ f) (ng : 0 ≤ g)
    (bf : rootNorm T f ≤ 1) (bg : rootNorm T g ≤ 1)
    (ht : 0 < τ) (hL : 0 < L) :
    let b := avgShift T q (S ∘ s) g
    let X := fun j => D (a/(t+s j+a))
    let Y := fun j => S a * X j * S (-a)
    (∀ j, rootNorm T (shift T (X j) f-f) ≤ u) →
    (∀ j, rootNorm T (shift T (Y j) g-g) ≤ u) →
    (∀ j, rootNorm T (shift T (Y j) b-b) ≤ u) →
    (∀ j, rootNorm T (shift T (S (s j)) b-b) ≤ u) →
    mass T.wt (clipEvent T f g b τ L) ≤
      2/τ^2 * (Real.sqrt (L⁻¹ + u) + (2+L)*u) := by
  intro b X Y df dg dy ds
  apply two_centers T hq (S ∘ s) X Y (S t) _ hf hg nf ng bf bg ht hL df dg dy ds
  intro j
  exact (change_center_ratio S D add mul ha (hs j)).trans (add _ _)

#print axioms two_centers_ratio
#print axioms clip_avg_sq
#print axioms pair_two_average
#print axioms two_centers
#print axioms change_center_ratio
end ConcreteF.TriEnergy
