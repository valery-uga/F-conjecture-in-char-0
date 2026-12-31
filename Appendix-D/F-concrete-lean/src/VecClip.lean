import VecClipRaw
import VecBasicMix

/-!
# Coverage after averaging a positive function

This is the clipping estimate (2) of Note I. All drifts are required only
at the finite list supporting the average. We first retain the individual
norms in the estimate, for use in simultaneous comparisons across places.
-/
open scoped Classical
open ConcreteF.Final
noncomputable section
namespace ConcreteF.TriEnergy

variable {k : Type*} [Field k] (T : Table k)
  {A : Type*} [Fintype A] {q : A → ℝ}
  {f g b : T.Point → ℝ} {u z τ L : ℝ}

/-- The convex combination of the indicated translated functions. -/
abbrev avgShift (q : A → ℝ) (s : A → Posn k) (f : T.Point → ℝ) :=
  mix T q (fun a => shift T (s a) f)

theorem finiteVec_avgShift (q : A → ℝ) (s : A → Posn k) (hf : FiniteVec T f) :
    FiniteVec T (avgShift T q s f) :=
  finiteVec_mix T q (fun a => hf.shift (s a))

theorem avgShift_nn (hq : IsLaw q) (s : A → Posn k) (nf : 0 ≤ f) :
    0 ≤ avgShift T q s f :=
  mix_nn T hq (fun a => shift_nonneg T (s a) nf)

theorem avgShift_mono (hq : IsLaw q) (s : A → Posn k) (h : f ≤ g) :
    avgShift T q s f ≤ avgShift T q s g :=
  mix_mono T hq (fun a => shift_mono T (s a) h)

theorem avgShift_sub (q : A → ℝ) (s : A → Posn k) (f g : T.Point → ℝ) :
    avgShift T q s (f-g) = avgShift T q s f - avgShift T q s g := by
  simp only [avgShift,shift_sub,mix_sub]

theorem pair_shift_diff (a : Posn k) (hf : FiniteVec T f) (hg : FiniteVec T g) :
    |pair T f g - pair T (shift T a f) g| ≤
      rootNorm T f * rootNorm T (shift T a g - g) := by
  have q := pair_le T (hf.shift a) ((hg.shift a).sub hg)
  rw [pair_sub_right T _ (hg.shift a) hg,pair_shift,rootNorm_shift] at q
  exact q

theorem pair_avgShift_diff (hq : IsLaw q) (s : A → Posn k)
    (hf : FiniteVec T f) (hg : FiniteVec T g)
    (dg : ∀ a, rootNorm T (shift T (s a) g-g) ≤ u) :
    |pair T f g - pair T (avgShift T q s f) g| ≤ rootNorm T f * u := by
  have step (a : A) :
      |pair T f g - pair T (shift T (s a) f) g| ≤ rootNorm T f * u :=
    (pair_shift_diff T _ hf hg).trans (mul_le_mul_of_nonneg_left (dg a) (rootNorm_nn T f))
  let P := fun a => pair T (shift T (s a) f) g
  have up : wgt q P ≤ pair T f g + rootNorm T f*u := by
    apply hq.le
    intro a
    dsimp [P]
    linarith only [(abs_le.mp (step a)).1]
  have lo : pair T f g - rootNorm T f*u ≤ wgt q P := by
    apply le_trans (hq.const _).symm.le
    apply wgt_mono hq.nn
    intro a
    dsimp [P]
    linarith only [(abs_le.mp (step a)).2]
  rw [avgShift,pair_mix_left T q (fun a => hf.shift (s a)) g]
  change |pair T f g - wgt q P| ≤ _
  rw [abs_le]
  constructor <;> linarith only [up,lo]

theorem clip_drift (hg : FiniteVec T g) (hb : FiniteVec T b)
    (hL : 0 ≤ L) (s : Posn k)
    (dg : rootNorm T (shift T s g - g) ≤ u)
    (db : rootNorm T (shift T s b - b) ≤ z) :
    rootNorm T (shift T s (g-L • b)⁺ - (g-L • b)⁺) ≤ u + L*z := by
  have hc := hg.sub (hb.smul L)
  rw [shift_posPart]
  apply (rootNorm_posPart_sub_le T (hc.shift s) hc).trans
  rw [shift_sub, shift_smul, sub_sub_sub_comm, ← smul_sub]
  apply (rootNorm_sub_le T ((hg.shift s).sub hg) (((hb.shift s).sub hb).smul L)).trans
  rw [rootNorm_smul,abs_of_nonneg hL]
  exact add_le_add dg (mul_le_mul_of_nonneg_left db hL)

/-- The norm-sensitive version pays only L⁻¹ times the squared norm
of g and the norm of f times the combined drift. -/
theorem clip_bound_general (hq : IsLaw q) (s : A → Posn k)
    (hf : FiniteVec T f) (hg : FiniteVec T g) (nf : 0 ≤ f) (ng : 0 ≤ g)
    (ht : 0 < τ) (hL : 0 < L)
    (dg : ∀ a, rootNorm T (shift T (s a) g-g) ≤ u)
    (db : ∀ a, rootNorm T (shift T (s a) (avgShift T q s f)-avgShift T q s f) ≤ z) :
    mass T.wt (clipEvent T f g (avgShift T q s f) τ L) ≤
      2/τ^2 * (L⁻¹*sqNorm T g + rootNorm T f * (u+L*z)) := by
  have hb := finiteVec_avgShift T q s hf
  have nb := avgShift_nn T hq s nf
  apply (clip_pair_mass T hf nf ht hL).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have k := pair_avgShift_diff T hq s hf (hg.sub (hb.smul L)).posPart
    (fun a => clip_drift T hg hb hL.le (s a) (dg a) (db a))
  linarith only [(abs_le.mp k).2,clip_pair_product T hb hg nb ng hL]

/-- Equation (2) of Note I. -/
theorem clip_bound (hq : IsLaw q) (s : A → Posn k)
    (hf : FiniteVec T f) (hg : FiniteVec T g) (nf : 0 ≤ f) (ng : 0 ≤ g)
    (bf : rootNorm T f ≤ 1) (bg : rootNorm T g ≤ 1)
    (ht : 0 < τ) (hL : 1 ≤ L) (hu : 0 ≤ u)
    (dg : ∀ a, rootNorm T (shift T (s a) g-g) ≤ u)
    (db : ∀ a, rootNorm T (shift T (s a) (avgShift T q s f)-avgShift T q s f) ≤ u) :
    mass T.wt (fun i => τ ≤ f (row T T.core i) ∧ τ ≤ g (row T T.core i) ∧
      avgShift T q s f (row T T.core i) < τ/(2*L)) ≤ 2/τ^2 * (L⁻¹ + (1+L)*u) := by
  have p : 0 < L := by linarith
  have a : sqNorm T g ≤ 1 := (rootNorm_sq T g).symm.le.trans (pow_le_one₀ (rootNorm_nn T g) bg)
  apply (clip_bound_general T hq s hf hg nf ng ht p dg db).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [add_mul,one_mul]
  exact add_le_add (mul_le_of_le_one_right (by positivity) a)
    (mul_le_of_le_one_left (by positivity) bf)

theorem clip_loss (hq : IsLaw q) (s : A → Posn k)
    (hf : FiniteVec T f) (hg : FiniteVec T g) (nf : 0 ≤ f) (ng : 0 ≤ g)
    (bf : rootNorm T f ≤ 1) (bg : rootNorm T g ≤ 1)
    {e δ : ℝ} (ht : 0 < τ) (hL : 1 ≤ L) (he : 0 ≤ e)
    (many : 64 ≤ L*δ*τ^2) (small : 128*(1+L)*e ≤ δ*τ^2)
    (dg : ∀ a, rootNorm T (shift T (s a) g-g) ≤ 2*e)
    (db : ∀ a, rootNorm T (shift T (s a) (avgShift T q s f)-avgShift T q s f) ≤ 2*e) :
    mass T.wt (fun i => τ ≤ f (row T T.core i) ∧ τ ≤ g (row T T.core i) ∧
      avgShift T q s f (row T T.core i) < τ/(2*L)) ≤ δ/16 :=
  (clip_bound T hq s hf hg nf ng bf bg ht hL (by positivity) dg db).trans
    (clip_budget ht hL many small)

#print axioms clip_pair_mass
#print axioms rootNorm_mix_shift_le
#print axioms clip_drift
#print axioms clip_bound_general
#print axioms clip_bound
#print axioms clip_loss
end ConcreteF.TriEnergy
