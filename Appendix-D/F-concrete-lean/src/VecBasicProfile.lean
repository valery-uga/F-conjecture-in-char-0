import VecBasicJoint

/-!
# Transferring a joint drift bound to a profile

The raw observables may have infinite support. Every norm comparison
uses a finite-support multiplier, as required for the weighted table.
-/
open scoped Classical BigOperators
open ConcreteF.Final
noncomputable section
namespace ConcreteF.TriEnergy

variable {k : Type*} [Field k] (T : Table k) {A : Type*} [Fintype A]
variable {f : T.Point → ℝ} {q : A → ℝ} {e : ℝ}

theorem FiniteVec.mul_right {T : Table k} {f : T.Point → ℝ}
    (hf : FiniteVec T f) (g : T.Point → ℝ) : FiniteVec T (f*g) :=
  hf.of_zero (fun i h => by simp [h])

theorem rootNorm_mul_bound (hf : FiniteVec T f) {g : T.Point → ℝ}
    (hg : ∀ i, |g i| ≤ 1) : rootNorm T (f*g) ≤ rootNorm T f := by
  apply rootNorm_mono T (hf.mul_right g) hf
  intro i
  rw [Pi.mul_apply, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hg i)

theorem profile_near (hq : IsLaw q) (s : A → Posn k) (hf : FiniteVec T f)
    (X : T.Point → ℝ) (hX : ∀ i, |X i| ≤ 1)
    (d : ∀ a, rootNorm T (shift T (s a) f - f) ≤ e) :
    rootNorm T (avgShift T q s (f*X) - f * avgShift T q s X) ≤ e := by
  let F (a : A) := (shift T (s a) f-f) * shift T (s a) X
  have hf' (a : A) : FiniteVec T (F a) := ((hf.shift _).sub hf).mul_right _
  have eq : avgShift T q s (f*X) - f * avgShift T q s X = mix T q F := by
    funext i
    simp only [F,avgShift,shift,mix,wgt,Pi.sub_apply,Pi.mul_apply,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [eq]
  refine (rootNorm_mix_le T hq hf').trans (hq.le fun a => ?_)
  apply (rootNorm_mul_bound T ((hf.shift _).sub hf) (g := shift T (s a) X) ?_).trans (d a)
  exact fun i => hX (T.act (s a)⁻¹ i)

theorem profile_bound (hq : IsLaw q) (s : A → Posn k) (hf : FiniteVec T f)
    (X : T.Point → ℝ) (hX : ∀ i, |X i| ≤ 1) (g : Posn k)
    (d : ∀ a, rootNorm T (shift T (s a) f - f) ≤ e)
    (dg : rootNorm T (shift T g f - f) ≤ e)
    (db : rootNorm T (shift T g (avgShift T q s (f*X)) - avgShift T q s (f*X)) ≤ 2*e) :
    rootNorm T (f * (shift T g (avgShift T q s X) - avgShift T q s X)) ≤ 5*e := by
  let b := avgShift T q s (f*X)
  let p := avgShift T q s X
  have hb : FiniteVec T b := finiteVec_avgShift T q s (hf.mul_right X)
  have hp (i : T.Point) : |p i| ≤ 1 := by
    have avg : p i = wgt q (fun a => X (T.act (s a)⁻¹ i)) := rfl
    rw [avg,abs_le]
    refine ⟨?_,hq.le fun a => (abs_le.mp (hX _)).2⟩
    exact (hq.const (-1)).symm.trans_le (wgt_mono hq.nn (fun a => (abs_le.mp (hX _)).1))
  have ht : rootNorm T (b-f*p) ≤ e := profile_near T hq s hf X hX d
  have ht' : rootNorm T (shift T g (f*p)-shift T g b) ≤ e := by
    rw [rootNorm_shift_sub, rootNorm_sub_comm]
    exact ht
  have h₁ : rootNorm T (f * shift T g p - shift T g (f*p)) ≤ e := by
    rw [show shift T g (f*p) = shift T g f * shift T g p from rfl, ← sub_mul]
    apply (rootNorm_mul_bound T (hf.sub (hf.shift g)) (g := shift T g p)
      (fun i => hp (T.act g⁻¹ i))).trans
    rw [rootNorm_sub_comm]
    exact dg
  have h₂ := rootNorm_triangle T (hb.shift g) hb (hf.mul_right p)
  have h₃ := rootNorm_triangle T ((hf.mul_right p).shift g) (hb.shift g) (hf.mul_right p)
  rw [mul_sub]
  refine (rootNorm_triangle T (hf.mul_right (shift T g p)) ((hf.mul_right p).shift g)
    (hf.mul_right p)).trans ?_
  change rootNorm T (shift T g b-b) ≤ 2*e at db
  linarith only [ht,ht',h₁,h₂,h₃,db]

#print axioms profile_bound
end ConcreteF.TriEnergy
