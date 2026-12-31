import VecTreeDrift
import VecTreeKernel

/-!
# Comparison of the two energies at a common averaging vector

For each fixed pair of samples the inner average is a commuting linear
contraction. Move the average on the first argument of the inner product
onto the second by inversion of the multipliers. Crucially the error
depends on the movement of b, not on the movement of the original f.
-/
open scoped Classical BigOperators
open ConcreteF.Final
noncomputable section
namespace ConcreteF.TriEnergy.Tree

variable {k : Type*} [Field k] {G I A : Type*} [Group G] [Fintype I] [Fintype A]
    {T : Table k} {D : I → G →* Posn k} {w : I → ℝ}
    {f : Vectors T I}

structure Compatible (T : Table k) (D : I → G →* Posn k) (w : I → ℝ)
    (E : Vectors T I → ℝ) : Prop where
  nn : ∀ f, 0 ≤ E f
  bound : ∀ f, (∀ i, FiniteVec T (f i)) → E f ≤ familySq T w f
  compare : ∀ (S : Finset G) (p : ↥S → ℝ) (f : Vectors T I),
    (∀ i, FiniteVec T (f i)) → familySq T w f ≤ 1 →
    let b := average T D p Subtype.val f
    |E f - E b| ≤ E (f-b) + 2 * familyNorm T w (backward T D p Subtype.val b - b)

theorem Contract.compatible (K : Contract T D w) (hw : ∀ i, 0 ≤ w i) :
    Compatible T D w (fun g => familySq T w (K.op g)) := by
  refine ⟨fun _ => familySq_nonneg T w hw _,K.bound,?_⟩
  intro S p f hf size b
  have hb : ∀ i, FiniteVec T (b i) := average_finite T D hf p Subtype.val
  let z := backward T D p Subtype.val b
  have hz : ∀ i, FiniteVec T (z i) := backward_finite T D hb p Subtype.val
  have uf := K.finite f hf
  have ub := K.finite b hb
  have uz := K.finite z hz
  have ad : K.op z = backward T D p Subtype.val (K.op b) :=
    K.comm S p (fun a => a.val⁻¹) b
  have cross : familyPair T w (K.op f) (K.op (b-z)) =
      familyPair T w (K.op f) (K.op b) - familySq T w (K.op b) := by
    rw [K.sub, familyPair_sub_right T w _ ub uz, ad, ← average_pair D w p Subtype.val uf ub,
      ← K.comm S p Subtype.val f, familyPair_self]
  have nn := familyNorm_nn T w (K.op (b-z))
  have small : familyNorm T w (K.op (b-z)) ≤ familyNorm T w (z-b) := by
    rw [familyNorm_sub_comm T w z b]
    exact Real.sqrt_le_sqrt (K.bound _ (fun i => (hb i).sub (hz i)))
  have test := (familyPair_le T w hw uf (K.finite (b-z) (fun i => (hb i).sub (hz i)))).trans
    ((mul_le_of_le_one_left nn (norm_of_unit ((K.bound f hf).trans size))).trans small)
  rw [cross] at test
  have pos := familySq_nonneg T w hw (K.op f - K.op b)
  change |familySq T w (K.op f) - familySq T w (K.op b)| ≤
    familySq T w (K.op (f-b)) + 2 * familyNorm T w (z-b)
  rw [K.sub]
  rw [familySq_sub T w uf ub] at pos ⊢
  exact abs_le.mpr ⟨by linarith only [pos,(abs_le.mp test).1],
    by linarith only [(abs_le.mp test).2]⟩

theorem Compatible.mix {q : A → ℝ} (hq : IsLaw q) {F : A → Vectors T I → ℝ}
    (hF : ∀ a, Compatible T D w (F a)) :
    Compatible T D w (fun f => wgt q (fun a => F a f)) := by
  refine ⟨fun f => wgt_nn hq.nn (fun a => (hF a).nn f),
    fun f hf => hq.le (fun a => (hF a).bound f hf),?_⟩
  intro S p f hf size b
  let err := 2 * familyNorm T w (backward T D p Subtype.val b - b)
  have eq : wgt q (fun a => F a f) - wgt q (fun a => F a b) =
      wgt q (fun a => F a f - F a b) := by
    simp only [wgt,mul_sub,Finset.sum_sub_distrib]
  rw [eq]
  have le : |wgt q (fun a => F a f - F a b)| ≤
      wgt q (fun a => |F a f - F a b|) := by
    unfold wgt
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
    simp only [abs_mul,abs_of_nonneg (hq.nn _)]
  refine (le.trans (wgt_mono hq.nn
    (g := fun a => F a (f-b) + err) (fun a => (hF a).compare S p f hf size))).trans_eq ?_
  rw [wgt_add q (fun a => F a (f-b)) (fun _ => err),hq.const]

theorem energy_compatible (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    {q : A → ℝ} (hq : IsLaw q) (x : A → k) (m c l u : I → k) :
    Compatible T (action m c) w (energy T m c w q x l u) := by
  rw [show energy T m c w q x l u =
      fun f => wgt q (fun b => wgt q (fun d => familySq T w (blend T m c q
        (fun a i => x a - l i * x b - u i * x d) f))) from
    funext (energy_eq T m c w q x l u)]
  apply Compatible.mix hq
  intro b
  apply Compatible.mix hq
  intro d
  exact (rowKernel T m c w hw hq (fun a i => x a - l i * x b - u i * x d)).compatible hw

#print axioms Contract.compatible
#print axioms energy_compatible
end ConcreteF.TriEnergy.Tree
