import FRMomEnergyVec

/-!
# Finite-support functions on the expanded table

All scalar products and squared norms use table weights on the whole
position group. The support restricts the calculations to finite sums.
None of these identities presupposes invariance of the chosen finite core.
-/
open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.Motions
noncomputable section
namespace ConcreteF.TriEnergy

variable {k : Type*} [Field k] (T : Table k)
variable {A I : Type*} [Fintype A] [Fintype I]

def FiniteVec (f : T.Point → ℝ) : Prop := Function.HasFiniteSupport f
def pair (f g : T.Point → ℝ) := ∑' i, T.vol i * f i * g i
def rootNorm (f : T.Point → ℝ) := Real.sqrt (sqNorm T f)
def familySq (w : I → ℝ) (v : I → T.Point → ℝ) :=
  wgt w (fun i => sqNorm T (v i))
def familyPair (w : I → ℝ) (v z : I → T.Point → ℝ) :=
  wgt w (fun i => pair T (v i) (z i))
def familyNorm (w : I → ℝ) (v : I → T.Point → ℝ) := Real.sqrt (familySq T w v)
def familyMix (q : A → ℝ) (V : A → I → T.Point → ℝ) :=
  fun i => mix T q (fun a => V a i)

theorem vol_nn (i : T.Point) : 0 ≤ T.vol i := div_nonneg (T.nn _) (Nat.cast_nonneg _)

theorem finiteVec_of_rows (U : Finset (Posn k)) (f : T.Point → ℝ)
    (h : ∀ i, i.1 ∉ U → f i = 0) : FiniteVec T f := by
  apply (Set.finite_range (row T U)).subset
  intro i hi
  have a : i.1 ∈ U := by_contra fun b => hi (h i b)
  exact ⟨(⟨i.1,a⟩,i.2), rfl⟩

theorem finiteVec_indicator (W : T.Active → Prop) : FiniteVec T (indicator T W) :=
  finiteVec_of_rows T T.core _ (indicator_support T W)

theorem finiteVec_zero : FiniteVec T 0 := by
  change (Function.support (0 : T.Point → ℝ)).Finite
  rw [Function.support_zero]
  exact Set.finite_empty

namespace FiniteVec
variable {T} {f g : T.Point → ℝ}

theorem finite (hf : FiniteVec T f) : (Function.support f).Finite := hf
theorem of_zero (hf : FiniteVec T f) (e : ∀ i, f i = 0 → g i = 0) : FiniteVec T g :=
  hf.finite.subset (fun i h a => h (e i a))

theorem add (hf : FiniteVec T f) (hg : FiniteVec T g) : FiniteVec T (f+g) :=
  Function.HasFiniteSupport.add hf hg

theorem sub (hf : FiniteVec T f) (hg : FiniteVec T g) : FiniteVec T (f-g) :=
  Function.HasFiniteSupport.sub hf hg

theorem neg (hf : FiniteVec T f) : FiniteVec T (-f) :=
  Function.HasFiniteSupport.neg hf

theorem smul (hf : FiniteVec T f) (r : ℝ) : FiniteVec T (r • f) :=
  hf.of_zero (fun i e => by simp [e])

theorem shift (hf : FiniteVec T f) (g : Posn k) : FiniteVec T (shift T g f) :=
  hf.finite.preimage (T.act g⁻¹).injective.injOn

theorem abs (hf : FiniteVec T f) : FiniteVec T |f| :=
  hf.of_zero (fun i e => by simp [e])

theorem posPart (hf : FiniteVec T f) : FiniteVec T f⁺ :=
  hf.of_zero (fun i e => by simp [e])

theorem min_one (hf : FiniteVec T f) : FiniteVec T (fun i => min (f i) 1) :=
  hf.of_zero (fun i e => by simp [e])

theorem pair_summable (hf : FiniteVec T f) (g : T.Point → ℝ) :
    Summable (fun i => T.vol i * f i * g i) :=
  summable_of_hasFiniteSupport (hf.of_zero (g := fun i => T.vol i * f i * g i)
    (fun i e => by simp [e]) : Function.HasFiniteSupport _)

theorem sq_summable (hf : FiniteVec T f) : Summable (fun i => T.vol i * f i ^2) :=
  summable_of_hasFiniteSupport (hf.of_zero (g := fun i => T.vol i * f i ^2)
    (fun i e => by simp [e]) : Function.HasFiniteSupport _)

end FiniteVec

theorem finiteVec_mix (q : A → ℝ) {f : A → T.Point → ℝ} (hf : ∀ a, FiniteVec T (f a)) :
    FiniteVec T (mix T q f) :=
  Function.HasFiniteSupport.sum (f := fun a => q a • f a) (fun a => (hf a).smul _) _

omit [Fintype A] in
theorem finiteVec_sum (s : Finset A) {f : A → T.Point → ℝ} (hf : ∀ a, FiniteVec T (f a)) :
    FiniteVec T (∑ a ∈ s, f a) := by
  rw [show (∑ a ∈ s, f a) = (fun i => ∑ a ∈ s, f a i) from funext (fun _ => Finset.sum_apply _ _ _)]
  exact Function.HasFiniteSupport.sum hf s

theorem mix_eq_sum (q : A → ℝ) (f : A → T.Point → ℝ) :
    mix T q f = ∑ a, q a • f a := by
  funext i
  rw [Finset.sum_apply]
  rfl

theorem shift_add (g : Posn k) (f h : T.Point → ℝ) :
    shift T g (f+h) = shift T g f + shift T g h := rfl

theorem shift_sub (g : Posn k) (f h : T.Point → ℝ) :
    shift T g (f-h) = shift T g f - shift T g h := rfl

theorem shift_smul (g : Posn k) (r : ℝ) (f : T.Point → ℝ) :
    shift T g (r • f) = r • shift T g f := rfl

theorem shift_posPart (g : Posn k) (f : T.Point → ℝ) :
    shift T g f⁺ = (shift T g f)⁺ := rfl

theorem shift_abs (g : Posn k) (f : T.Point → ℝ) :
    shift T g |f| = |shift T g f| := rfl

theorem shift_nonneg (g : Posn k) {f : T.Point → ℝ} (hf : 0 ≤ f) :
    0 ≤ shift T g f := fun i => hf (T.act g⁻¹ i)

theorem shift_mono (g : Posn k) {f h : T.Point → ℝ} (le : f ≤ h) :
    shift T g f ≤ shift T g h := fun _ => le _

theorem pair_self (f : T.Point → ℝ) : pair T f f = sqNorm T f := by
  simp only [pair, sqNorm, sq, mul_assoc]

theorem pair_comm (f g : T.Point → ℝ) : pair T f g = pair T g f :=
  tsum_congr (fun _ => mul_right_comm _ _ _)

theorem pair_shift (g : Posn k) (f h : T.Point → ℝ) :
    pair T (shift T g f) (shift T g h) = pair T f h := by
  simpa only [pair, shift, Table.vol_act] using
    (T.act g⁻¹).tsum_eq (fun i => T.vol i * f i * h i)

theorem pair_shift_left (g : Posn k) (f h : T.Point → ℝ) :
    pair T (shift T g f) h = pair T f (shift T g⁻¹ h) := by
  rw [← pair_shift T g⁻¹, ← shift_mul, inv_mul_cancel, shift_one]

theorem pair_shift_right (g : Posn k) (f h : T.Point → ℝ) :
    pair T f (shift T g h) = pair T (shift T g⁻¹ f) h := by
  rw [pair_comm, pair_shift_left, pair_comm]

theorem pair_nonneg {f h : T.Point → ℝ} (hf : 0 ≤ f) (hh : 0 ≤ h) :
    0 ≤ pair T f h :=
  tsum_nonneg fun i => mul_nonneg (mul_nonneg (vol_nn T i) (hf i)) (hh i)

theorem pair_add_left {f g : T.Point → ℝ} (hf : FiniteVec T f) (hg : FiniteVec T g)
    (h : T.Point → ℝ) : pair T (f+g) h = pair T f h + pair T g h := by
  unfold pair
  rw [← (hf.pair_summable h).tsum_add (hg.pair_summable h)]
  simp only [Pi.add_apply, mul_add, add_mul]

theorem pair_add_right (f : T.Point → ℝ) {g h : T.Point → ℝ}
    (hg : FiniteVec T g) (hh : FiniteVec T h) :
    pair T f (g+h) = pair T f g + pair T f h := by
  rw [pair_comm, pair_add_left T hg hh, pair_comm T g, pair_comm T h]

theorem pair_sub_left {f g : T.Point → ℝ} (hf : FiniteVec T f) (hg : FiniteVec T g)
    (h : T.Point → ℝ) : pair T (f-g) h = pair T f h - pair T g h := by
  unfold pair
  rw [← (hf.pair_summable h).tsum_sub (hg.pair_summable h)]
  simp only [Pi.sub_apply, mul_sub, sub_mul]

theorem pair_sub_right (f : T.Point → ℝ) {g h : T.Point → ℝ}
    (hg : FiniteVec T g) (hh : FiniteVec T h) :
    pair T f (g-h) = pair T f g - pair T f h := by
  rw [pair_comm, pair_sub_left T hg hh, pair_comm T g, pair_comm T h]

theorem pair_smul_left (r : ℝ) (f h : T.Point → ℝ) :
    pair T (r • f) h = r * pair T f h := by
  unfold pair
  rw [← tsum_mul_left]
  refine tsum_congr (fun i => ?_)
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem pair_smul_right (r : ℝ) (f h : T.Point → ℝ) :
    pair T f (r • h) = r * pair T f h := by
  rw [pair_comm, pair_smul_left, pair_comm]

theorem rootNorm_nn (f : T.Point → ℝ) : 0 ≤ rootNorm T f := Real.sqrt_nonneg _
theorem rootNorm_sq (f : T.Point → ℝ) : (rootNorm T f)^2 = sqNorm T f :=
  Real.sq_sqrt (sqNorm_nn T f)

theorem rootNorm_shift (g : Posn k) (f : T.Point → ℝ) :
    rootNorm T (shift T g f) = rootNorm T f := by rw [rootNorm, sqNorm_shift]; rfl

#print axioms pair_shift_left
#print axioms finiteVec_mix
end ConcreteF.TriEnergy
