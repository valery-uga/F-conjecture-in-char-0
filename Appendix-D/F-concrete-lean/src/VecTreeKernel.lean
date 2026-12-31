import VecTreeAdjoint

/-!
# Linear contractions in the finite row energy

An argument of zero gives zero, rather than a group element. At every
nonzero argument the subgroup law implies exact commutation with every
chosen average, including the adjoint.
-/
open scoped Classical BigOperators
open ConcreteF.Final
noncomputable section
namespace ConcreteF.TriEnergy.Tree

variable {k I A B : Type*} [Field k] (T : Table k)
    [Fintype A] [Fintype B] {G : Type*} [Group G]

structure Contract [Fintype I] (D : I → G →* Posn k) (w : I → ℝ) where
  op : Vectors T I → Vectors T I
  finite : ∀ f, (∀ i, FiniteVec T (f i)) → ∀ i, FiniteVec T (op f i)
  sub : ∀ f h, op (f-h) = op f - op h
  comm : ∀ (S : Finset G) (q : ↥S → ℝ) (x : ↥S → G) f,
    op (average T D q x f) = average T D q x (op f)
  bound : ∀ f, (∀ i, FiniteVec T (f i)) → familySq T w (op f) ≤ familySq T w f

variable (m c : I → k)

def action (m c : I → k) (i : I) := rowHom (m i) (c i)

theorem dilate_finite {f : T.Point → ℝ} (hf : FiniteVec T f) (a b r : k) :
    FiniteVec T (dilate T a b r f) := by
  unfold dilate
  split
  · exact finiteVec_zero T
  exact hf.shift _

theorem dilate_sq (a b r : k) (f : T.Point → ℝ) :
    sqNorm T (dilate T a b r f) ≤ sqNorm T f := by
  unfold dilate
  split
  · rw [sqNorm_zero]; exact sqNorm_nn _ _
  rw [sqNorm_shift]

theorem dilate_sub (a b r : k) (f h : T.Point → ℝ) :
    dilate T a b r (f-h) = dilate T a b r f - dilate T a b r h := by
  unfold dilate
  split
  · simp
  rfl

theorem dilate_mix (a b r : k) (q : A → ℝ) (f : A → T.Point → ℝ) :
    dilate T a b r (mix T q f) = mix T q (fun j => dilate T a b r (f j)) := by
  by_cases hr : r = 0
  · subst r
    funext i
    simp [dilate_zero,mix,wgt]
  simp only [dilate,dif_neg hr,shift_mix]

theorem dilate_shift (a b r : k) (x : kˣ) (f : T.Point → ℝ) :
    dilate T a b r (shift T (rowOp a b x) f) =
      shift T (rowOp a b x) (dilate T a b r f) := by
  rw [← dilate_unit,← dilate_mul,mul_comm, dilate_mul,dilate_unit]

def blend (q : A → ℝ) (r : A → I → k) (f : Vectors T I) : Vectors T I :=
  fun i => mix T q (fun a => dilate T (m i) (c i) (r a i) (f i))

theorem blend_average (q : A → ℝ) (r : A → I → k)
    (p : B → ℝ) (x : B → kˣ) (f : Vectors T I) :
    blend T m c q r (average T (action m c) p x f) =
      average T (action m c) p x (blend T m c q r f) := by
  funext i
  change mix T q (fun a => dilate T (m i) (c i) (r a i)
    (mix T p fun b => shift T (rowOp (m i) (c i) (x b)) (f i))) =
    mix T p (fun b => shift T (rowOp (m i) (c i) (x b))
      (mix T q (fun a => dilate T (m i) (c i) (r a i) (f i))))
  simp only [dilate_mix,dilate_shift,shift_mix]
  exact mix_comm T q p (fun a b => shift T (rowOp (m i) (c i) (x b))
    (dilate T (m i) (c i) (r a i) (f i)))

variable [Fintype I] (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)

def rowKernel (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    {q : A → ℝ} (hq : IsLaw q) (r : A → I → k) :
    Contract T (action m c) w where
  op := blend T m c q r
  finite f hf i := finiteVec_mix T q fun a => dilate_finite T (hf i) _ _ _
  sub f h := by
    funext i
    simp only [blend,Pi.sub_apply,dilate_sub]
    exact mix_sub T q (fun a => dilate T (m i) (c i) (r a i) (f i))
      (fun a => dilate T (m i) (c i) (r a i) (h i))
  comm _ p x f := blend_average T m c q r p x f
  bound f hf := by
    apply wgt_mono hw
    intro i
    exact (sqNorm_mix_le T hq (f := fun a => dilate T (m i) (c i) (r a i) (f i))
      (fun _ => dilate_finite T (hf i) _ _ _)).trans (hq.le (fun _ => dilate_sq T _ _ _ _))

def energy (w : I → ℝ) (q : A → ℝ) (x : A → k) (l u : I → k) (f : Vectors T I) :=
  wgt w (fun i => rowEnergy T q x (m i) (c i) (l i) (u i) (f i))

theorem energy_eq (q : A → ℝ) (x : A → k) (l u : I → k) (f : Vectors T I) :
    energy T m c w q x l u f =
      wgt q (fun b => wgt q (fun d => familySq T w (blend T m c q
        (fun a i => x a - l i * x b - u i * x d) f))) := by
  unfold energy rowEnergy
  rw [swap]
  exact wgt_congr _ fun _ => swap _ _ _

#print axioms blend_average
#print axioms rowKernel
#print axioms energy_eq
end ConcreteF.TriEnergy.Tree
