import VecBasicMix

/-!
# Weighted finite direct sums on a table

The vectors vary with a component index. The law of an average is
common to the components. All the estimates are valid for weights
that vanish on some components.
-/
open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.Motions
noncomputable section
namespace ConcreteF.TriEnergy

variable {k : Type*} [Field k] (T : Table k)
variable {I A : Type*} [Fintype I] [Fintype A]
variable (w : I → ℝ) {f g h : I → T.Point → ℝ}

theorem familySq_nonneg (hw : ∀ i, 0 ≤ w i) (f : I → T.Point → ℝ) :
    0 ≤ familySq T w f := wgt_nn hw (fun _ => sqNorm_nn _ _)

theorem familyNorm_nn (f : I → T.Point → ℝ) : 0 ≤ familyNorm T w f :=
  Real.sqrt_nonneg _

theorem familyNorm_sq (hw : ∀ i, 0 ≤ w i) (f : I → T.Point → ℝ) :
    (familyNorm T w f)^2 = familySq T w f := Real.sq_sqrt (familySq_nonneg T w hw f)

theorem familyPair_comm (f g : I → T.Point → ℝ) :
    familyPair T w f g = familyPair T w g f :=
  wgt_congr _ (fun _ => pair_comm _ _ _)

theorem familyPair_self (f : I → T.Point → ℝ) :
    familyPair T w f f = familySq T w f :=
  wgt_congr _ (fun _ => pair_self _ _)

theorem familyPair_nonneg (hw : ∀ i, 0 ≤ w i) (hf : 0 ≤ f) (hg : 0 ≤ g) :
    0 ≤ familyPair T w f g := wgt_nn hw (fun i => pair_nonneg T (hf i) (hg i))

theorem familyPair_add_left (hf : ∀ i, FiniteVec T (f i)) (hg : ∀ i, FiniteVec T (g i))
    (h : I → T.Point → ℝ) :
    familyPair T w (f+g) h = familyPair T w f h + familyPair T w g h := by
  unfold familyPair
  rw [← wgt_add]
  exact wgt_congr _ (fun i => pair_add_left T (hf i) (hg i) _)

theorem familyPair_add_right (f : I → T.Point → ℝ) (hg : ∀ i, FiniteVec T (g i))
    (hh : ∀ i, FiniteVec T (h i)) :
    familyPair T w f (g+h) = familyPair T w f g + familyPair T w f h := by
  rw [familyPair_comm, familyPair_add_left T w hg hh, familyPair_comm T w g, familyPair_comm T w h]

theorem familyPair_sub_left (hf : ∀ i, FiniteVec T (f i)) (hg : ∀ i, FiniteVec T (g i))
    (h : I → T.Point → ℝ) :
    familyPair T w (f-g) h = familyPair T w f h - familyPair T w g h := by
  unfold familyPair wgt
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.sub_apply, pair_sub_left T (hf i) (hg i), mul_sub]

theorem familyPair_sub_right (f : I → T.Point → ℝ) (hg : ∀ i, FiniteVec T (g i))
    (hh : ∀ i, FiniteVec T (h i)) :
    familyPair T w f (g-h) = familyPair T w f g - familyPair T w f h := by
  rw [familyPair_comm, familyPair_sub_left T w hg hh, familyPair_comm T w g, familyPair_comm T w h]

theorem familyPair_smul_left (r : ℝ) (f g : I → T.Point → ℝ) :
    familyPair T w (r • f) g = r * familyPair T w f g := by
  unfold familyPair
  rw [← mul_wgt]
  exact wgt_congr _ (fun _ => pair_smul_left T _ _ _)

theorem familyPair_smul_right (r : ℝ) (f g : I → T.Point → ℝ) :
    familyPair T w f (r • g) = r * familyPair T w f g := by
  rw [familyPair_comm, familyPair_smul_left, familyPair_comm]

theorem familySq_smul (r : ℝ) (f : I → T.Point → ℝ) :
    familySq T w (r • f) = r^2 * familySq T w f := by
  rw [← familyPair_self, familyPair_smul_left, familyPair_smul_right, familyPair_self,
    ← mul_assoc, sq]

theorem familyNorm_smul (r : ℝ) (f : I → T.Point → ℝ) :
    familyNorm T w (r • f) = |r| * familyNorm T w f := by
  rw [familyNorm, familySq_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, familyNorm]

theorem familySq_sub (hf : ∀ i, FiniteVec T (f i)) (hg : ∀ i, FiniteVec T (g i)) :
    familySq T w (f-g) = familySq T w f + familySq T w g - 2 * familyPair T w f g := by
  rw [← familyPair_self, familyPair_sub_left T w hf hg, familyPair_sub_right T w f hf hg,
      familyPair_sub_right T w g hf hg, familyPair_self, familyPair_self, familyPair_comm T w g]
  ring

theorem familySq_add (hf : ∀ i, FiniteVec T (f i)) (hg : ∀ i, FiniteVec T (g i)) :
    familySq T w (f+g) = familySq T w f + familySq T w g + 2 * familyPair T w f g := by
  rw [← familyPair_self, familyPair_add_left T w hf hg, familyPair_add_right T w f hf hg,
      familyPair_add_right T w g hf hg, familyPair_self, familyPair_self, familyPair_comm T w g]
  ring

theorem familyPair_le (hw : ∀ i, 0 ≤ w i) (hf : ∀ i, FiniteVec T (f i))
    (hg : ∀ i, FiniteVec T (g i)) :
    |familyPair T w f g| ≤ familyNorm T w f * familyNorm T w g := by
  apply quadCS (familySq_nonneg T w hw f) (familySq_nonneg T w hw g)
  intro t
  have z := familySq_nonneg T w hw (f - t • g)
  rwa [familySq_sub T w hf (g := t • g) (fun i => (hg i).smul t),
    familySq_smul, familyPair_smul_right] at z

theorem familyNorm_add_le (hw : ∀ i, 0 ≤ w i) (hf : ∀ i, FiniteVec T (f i))
    (hg : ∀ i, FiniteVec T (g i)) :
    familyNorm T w (f+g) ≤ familyNorm T w f + familyNorm T w g := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨add_nonneg (familyNorm_nn T w f) (familyNorm_nn T w g),?_⟩
  rw [familySq_add T w hf hg, add_sq, familyNorm_sq T w hw, familyNorm_sq T w hw]
  linarith only [(le_abs_self _).trans (familyPair_le T w hw hf hg)]

theorem familyNorm_sub_le (hw : ∀ i, 0 ≤ w i) (hf : ∀ i, FiniteVec T (f i))
    (hg : ∀ i, FiniteVec T (g i)) :
    familyNorm T w (f-g) ≤ familyNorm T w f + familyNorm T w g := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨add_nonneg (familyNorm_nn T w f) (familyNorm_nn T w g),?_⟩
  rw [familySq_sub T w hf hg, add_sq, familyNorm_sq T w hw, familyNorm_sq T w hw]
  linarith only [(neg_le_abs _).trans (familyPair_le T w hw hf hg)]

theorem familyNorm_sub_comm (f g : I → T.Point → ℝ) :
    familyNorm T w (f-g) = familyNorm T w (g-f) := by
  rw [show f-g = (-1 : ℝ) • (g-f) by rw [neg_one_smul, neg_sub],
    familyNorm_smul, abs_neg, abs_one, one_mul]

theorem familyNorm_triangle (hw : ∀ i, 0 ≤ w i) (hf : ∀ i, FiniteVec T (f i))
    (hg : ∀ i, FiniteVec T (g i)) (hh : ∀ i, FiniteVec T (h i)) :
    familyNorm T w (f-h) ≤ familyNorm T w (f-g) + familyNorm T w (g-h) := by
  simpa only [sub_add_sub_cancel] using familyNorm_add_le T w hw
    (f := f-g) (g := g-h) (fun i => (hf i).sub (hg i)) (fun i => (hg i).sub (hh i))

variable {V : A → I → T.Point → ℝ} {q : A → ℝ}

omit [Fintype I] in
theorem finiteVec_familyMix (q : A → ℝ) (hV : ∀ a i, FiniteVec T (V a i)) (i : I) :
    FiniteVec T (familyMix T q V i) :=
  finiteVec_mix T q (fun a => hV a i)

theorem familyPair_mix_left (q : A → ℝ) (hV : ∀ a i, FiniteVec T (V a i))
    (f : I → T.Point → ℝ) :
    familyPair T w (familyMix T q V) f = wgt q (fun a => familyPair T w (V a) f) := by
  unfold familyPair
  rw [← swap w q (fun i a => pair T (V a i) (f i))]
  exact wgt_congr _ (fun i => pair_mix_left T q (fun a => hV a i) (f i))

theorem familyPair_mix_right (f : I → T.Point → ℝ) (q : A → ℝ)
    (hV : ∀ a i, FiniteVec T (V a i)) :
    familyPair T w f (familyMix T q V) = wgt q (fun a => familyPair T w f (V a)) := by
  rw [familyPair_comm, familyPair_mix_left T w q hV]
  exact wgt_congr _ (fun _ => familyPair_comm _ _ _ _)

theorem familyNorm_mix_le (hw : ∀ i, 0 ≤ w i) (hq : IsLaw q)
    (hV : ∀ a i, FiniteVec T (V a i)) :
    familyNorm T w (familyMix T q V) ≤ wgt q (fun a => familyNorm T w (V a)) := by
  let b := familyMix T q V
  have z := familyNorm_nn T w b
  rcases z.eq_or_lt with h|h
  · rw [← show 0 = familyNorm T w (familyMix T q V) from h]
    exact wgt_nn hq.nn (fun a => familyNorm_nn _ _ _)
  have hb : ∀ i, FiniteVec T (b i) := finiteVec_familyMix T q hV
  apply le_of_mul_le_mul_right _ h
  change familyNorm T w b * familyNorm T w b ≤ _
  rw [← sq, familyNorm_sq T w hw, ← familyPair_self, ← wgt_mul]
  rw [show familyPair T w b b = wgt q (fun a => familyPair T w (V a) b) from
    familyPair_mix_left T w q hV b]
  exact wgt_mono hq.nn (fun a => (le_abs_self _).trans (familyPair_le T w hw (hV a) hb))

theorem familySq_mix_le (hw : ∀ i, 0 ≤ w i) (hq : IsLaw q)
    (hV : ∀ a i, FiniteVec T (V a i)) :
    familySq T w (familyMix T q V) ≤ wgt q (fun a => familySq T w (V a)) := by
  unfold familySq
  rw [← swap w q (fun i a => sqNorm T (V a i))]
  exact wgt_mono hw (fun i => sqNorm_mix_le T hq (fun a => hV a i))

#print axioms familyPair_le
#print axioms familyNorm_mix_le
end ConcreteF.TriEnergy
