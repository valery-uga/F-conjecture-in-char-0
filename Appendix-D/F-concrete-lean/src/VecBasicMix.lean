import VecBasicNorm

/-!
# Convex averages on finite supports

A linear combination has finite support when each input has finite support.
Only the inequalities require nonnegative, normalized coefficients.
-/
open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.Motions
noncomputable section
namespace ConcreteF.TriEnergy

variable {k : Type*} [Field k] (T : Table k)
variable {A : Type*} [Fintype A] {q : A → ℝ}

theorem pair_zero_left (g : T.Point → ℝ) : pair T 0 g = 0 := by simp [pair]
theorem pair_zero_right (g : T.Point → ℝ) : pair T g 0 = 0 := by simp [pair]

omit [Fintype A] in
theorem pair_sum_left (s : Finset A) {f : A → T.Point → ℝ}
    (hf : ∀ a, FiniteVec T (f a)) (g : T.Point → ℝ) :
    pair T (∑ a ∈ s, f a) g = ∑ a ∈ s, pair T (f a) g := by
  induction s using Finset.induction_on with
  | empty => simp [pair_zero_left]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      pair_add_left T (hf a) (finiteVec_sum T s hf), ih]

theorem pair_mix_left (q : A → ℝ) {f : A → T.Point → ℝ}
    (hf : ∀ a, FiniteVec T (f a)) (g : T.Point → ℝ) :
    pair T (mix T q f) g = wgt q (fun a => pair T (f a) g) := by
  rw [mix_eq_sum, pair_sum_left T _ (f := fun a => q a • f a)
    (fun a => (hf a).smul (q a))]
  simp only [wgt,pair_smul_left]

theorem pair_mix_right (f : T.Point → ℝ) (q : A → ℝ) {g : A → T.Point → ℝ}
    (hg : ∀ a, FiniteVec T (g a)) :
    pair T f (mix T q g) = wgt q (fun a => pair T f (g a)) := by
  rw [pair_comm, pair_mix_left T q hg]
  exact wgt_congr _ (fun _ => pair_comm T _ _)

theorem mix_nn (hq : IsLaw q) {f : A → T.Point → ℝ} (hf : ∀ a, 0 ≤ f a) :
    0 ≤ mix T q f := fun i =>
  wgt_nn hq.nn (f := fun a => f a i) (fun a => hf a i)

theorem mix_mono (hq : IsLaw q) {f g : A → T.Point → ℝ} (le : ∀ a, f a ≤ g a) :
    mix T q f ≤ mix T q g := fun i =>
  wgt_mono hq.nn (f := fun a => f a i) (g := fun a => g a i) (fun a => le a i)

theorem mix_const (hq : IsLaw q) (f : T.Point → ℝ) :
    mix T q (fun _ => f) = f := funext (fun i => hq.const (f i))

theorem mix_add (q : A → ℝ) (f g : A → T.Point → ℝ) :
    mix T q (fun a => f a + g a) = mix T q f + mix T q g :=
  funext (fun i => wgt_add _ (fun a => f a i) (fun a => g a i))

theorem mix_sub (q : A → ℝ) (f g : A → T.Point → ℝ) :
    mix T q (fun a => f a - g a) = mix T q f - mix T q g := by
  funext i
  simp only [mix,wgt,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

theorem mix_smul (q : A → ℝ) (r : ℝ) (f : A → T.Point → ℝ) :
    mix T q (fun a => r • f a) = r • mix T q f :=
  funext (fun i => mul_wgt _ (fun a => f a i) r)

theorem mix_linear (p q : A → ℝ) (r s : ℝ) (f : A → T.Point → ℝ) :
    mix T (r • p + s • q) f = r • mix T p f + s • mix T q f := by
  funext i
  simp only [mix,wgt,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,
    Finset.sum_add_distrib,add_mul,mul_assoc]

theorem mix_sub_const (hq : IsLaw q) (f : A → T.Point → ℝ) (g : T.Point → ℝ) :
    mix T q (fun a => f a - g) = mix T q f - g := by
  rw [mix_sub T q f (fun _ => g), mix_const T hq]

theorem mix_comm {B : Type*} [Fintype B] (p : A → ℝ) (q : B → ℝ)
    (f : A → B → T.Point → ℝ) :
    mix T p (fun a => mix T q (f a)) =
      mix T q (fun b => mix T p (fun a => f a b)) :=
  funext (fun i => swap _ _ (fun a b => f a b i))

omit [Fintype A] in
theorem rootNorm_sum_le (s : Finset A) {f : A → T.Point → ℝ}
    (hf : ∀ a, FiniteVec T (f a)) :
    rootNorm T (∑ a ∈ s, f a) ≤ ∑ a ∈ s, rootNorm T (f a) := by
  induction s using Finset.induction_on with
  | empty => simp [rootNorm_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (rootNorm_add_le T (hf a) (finiteVec_sum T s hf)).trans
      (add_le_add le_rfl ih)

theorem rootNorm_mix_le (hq : IsLaw q) {f : A → T.Point → ℝ}
    (hf : ∀ a, FiniteVec T (f a)) :
    rootNorm T (mix T q f) ≤ wgt q (fun a => rootNorm T (f a)) := by
  rw [mix_eq_sum]
  refine (rootNorm_sum_le T _ (f := fun a => q a • f a)
    (fun a => (hf a).smul (q a))).trans_eq ?_
  simp only [rootNorm_smul,abs_of_nonneg (hq.nn _), wgt]

theorem IsLaw.square (hq : IsLaw q) (f : A → ℝ) :
    (wgt q f)^2 ≤ wgt q (fun a => (f a)^2) := by
  let c := wgt q f
  have hh := wgt_nn hq.nn (f := fun a => (f a - c)^2) (fun _ => sq_nonneg _)
  have e : wgt q (fun a => (f a - c)^2) =
      wgt q (fun a => (f a)^2) - (2*c)*wgt q f + c^2 := by
    calc
      _ = wgt q (fun a => (f a)^2 - (2*c)*f a + c^2) := wgt_congr _ (fun _ => by ring)
      _ = _ := by
        rw [wgt_add _ (fun a => (f a)^2 - (2*c)*f a) (fun _ => c^2), hq.const]
        simp only [wgt, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum,
          mul_left_comm (q _) (2*c)]
  rw [e] at hh
  unfold c at hh
  linarith

theorem sqNorm_mix_le (hq : IsLaw q) {f : A → T.Point → ℝ}
    (hf : ∀ a, FiniteVec T (f a)) :
    sqNorm T (mix T q f) ≤ wgt q (fun a => sqNorm T (f a)) := by
  rw [← rootNorm_sq]
  refine (pow_le_pow_left₀ (rootNorm_nn _ _) (rootNorm_mix_le T hq hf) 2).trans ?_
  exact (hq.square (fun a => rootNorm T (f a))).trans_eq
    (wgt_congr _ fun a => rootNorm_sq T (f a))

theorem rootNorm_mix_shift_le (hq : IsLaw q) (g : A → Posn k)
    {f : T.Point → ℝ} (hf : FiniteVec T f) :
    rootNorm T (mix T q (fun a => shift T (g a) f)) ≤ rootNorm T f := by
  refine (rootNorm_mix_le T hq (fun a => hf.shift (g a))).trans_eq ?_
  simp only [rootNorm_shift,hq.const]

#print axioms sqNorm_mix_le
#print axioms pair_mix_left
end ConcreteF.TriEnergy
