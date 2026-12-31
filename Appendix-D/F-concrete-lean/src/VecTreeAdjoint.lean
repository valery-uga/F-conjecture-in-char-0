import VecTreeOrbit
import VecBasicMix

/-!
# Adjoint and positivity of common finite averages

All adjoint equalities are checked on arbitrary finite supports in the
table. The proof lets the permutation in each component be different.
-/
open scoped Classical BigOperators
open ConcreteF.Final
noncomputable section
namespace ConcreteF.TriEnergy.Tree

variable {k : Type*} [Field k] {G I A : Type*} [Group G] [Fintype I] [Fintype A]
    {T : Table k} (D : I → G →* Posn k) (w : I → ℝ)
    {f h : Vectors T I} {q : A → ℝ}

theorem average_pair (q : A → ℝ) (x : A → G)
    (hf : ∀ i, FiniteVec T (f i)) (hh : ∀ i, FiniteVec T (h i)) :
    familyPair T w (average T D q x f) h = familyPair T w f (backward T D q x h) := by
  apply wgt_congr
  intro i
  change pair T (mix T q (fun a => shift T (D i (x a)) (f i))) (h i) =
    pair T (f i) (mix T q (fun a => shift T (D i ((x a)⁻¹)) (h i)))
  rw [pair_mix_left T q (f := fun a => shift T (D i (x a)) (f i))
      (fun a => (hf i).shift _),
      pair_mix_right T (f i) q (g := fun a => shift T (D i ((x a)⁻¹)) (h i))
      (fun a => (hh i).shift _)]
  simp only [map_inv,pair_shift_left]

theorem average_pair' (q : A → ℝ) (x : A → G)
    (hf : ∀ i, FiniteVec T (f i)) (hh : ∀ i, FiniteVec T (h i)) :
    familyPair T w f (average T D q x h) = familyPair T w (backward T D q x f) h := by
  simpa only [backward,inv_inv] using
    (average_pair D w q (fun a => (x a)⁻¹) hf hh).symm

theorem average_sq (hw : ∀ i, 0 ≤ w i) (hq : IsLaw q) (x : A → G)
    (hf : ∀ i, FiniteVec T (f i)) :
    familySq T w (average T D q x f) ≤ familySq T w f := by
  apply wgt_mono hw
  intro i
  change sqNorm T (mix T q (fun a => shift T (D i (x a)) (f i))) ≤ sqNorm T (f i)
  refine (sqNorm_mix_le T hq (f := fun a => shift T (D i (x a)) (f i))
    (fun a => (hf i).shift _)).trans ?_
  simp only [sqNorm_shift,hq.const,le_refl]

theorem average_norm (hw : ∀ i, 0 ≤ w i) (hq : IsLaw q) (x : A → G)
    (hf : ∀ i, FiniteVec T (f i)) :
    familyNorm T w (average T D q x f) ≤ familyNorm T w f :=
  Real.sqrt_le_sqrt (average_sq D w hw hq x hf)

theorem average_sub_norm (hw : ∀ i, 0 ≤ w i) (hq : IsLaw q) (x : A → G)
    (hf : ∀ i, FiniteVec T (f i)) (hh : ∀ i, FiniteVec T (h i)) :
    familyNorm T w (average T D q x f - average T D q x h) ≤ familyNorm T w (f-h) := by
  rw [← average_sub]
  exact average_norm D w hw hq x (fun i => (hf i).sub (hh i))

theorem family_pair_pos (hw : ∀ i, 0 ≤ w i) (ff : 0 ≤ f) (hh : 0 ≤ h) :
    0 ≤ familyPair T w f h :=
  wgt_nn hw (fun i => pair_nonneg T (ff i) (hh i))

theorem family_sq_mono (hw : ∀ i, 0 ≤ w i) (hf : ∀ i, FiniteVec T (f i))
    (hh : ∀ i, FiniteVec T (h i)) (h0 : 0 ≤ h) (le : h ≤ f) :
    familySq T w h ≤ familySq T w f :=
  wgt_mono hw (fun i => sqNorm_mono T (hh i) (hf i)
    (fun a => by rw [abs_of_nonneg (h0 i a),abs_of_nonneg ((h0.trans le) i a)]; exact le i a))

theorem child_pair (hw : ∀ i, 0 ≤ w i) (hq : IsLaw q) (x : A → G)
    (hf : ∀ i, FiniteVec T (f i)) (hh : ∀ i, FiniteVec T (h i)) (h0 : 0 ≤ h) (le : h ≤ f) :
    familySq T w (average T D q x h) ≤
      familyPair T w (backward T D q x (average T D q x f)) h := by
  have fn := average_finite T D hf q x
  have hn := average_finite T D hh q x
  rw [← average_pair' D w q x fn hh]
  have g := family_pair_pos w hw (sub_nonneg.mpr (average_mono T D hq x le))
      (average_nonnegative T D hq x h0)
  have eq : familyPair T w (average T D q x f - average T D q x h) (average T D q x h) =
      familyPair T w (average T D q x f) (average T D q x h) -
      familySq T w (average T D q x h) := by
    simp only [familyPair,familySq,Pi.sub_apply,pair_sub_left T (fn _) (hn _),pair_self,
      wgt,mul_sub,Finset.sum_sub_distrib]
  rw [eq] at g
  exact sub_nonneg.mp g

#print axioms average_pair
#print axioms average_sq
#print axioms child_pair
end ConcreteF.TriEnergy.Tree
