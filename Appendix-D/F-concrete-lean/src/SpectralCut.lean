import SpectralSlice
import SignedCutTable

/-!
# Contractions and disjoint cut estimates

The quadratic form of a sum of positive terms on a subset is bounded
by the sum over all terms. The bound for a disjoint family uses this
once, so it does not grow with the number of parts.
-/

open scoped Classical BigOperators
open ConcreteF.Final
noncomputable section
namespace ConcreteF.TriEnergy.Spectral

variable {k G A S J : Type*} [Field k] [CommGroup G] [Fintype A]
    (T : Table k) (D : G →* Posn k) {q : S → A → ℝ} (hq : ∀ v, IsLaw (q v))
    (x : S → A → G) {f : T.Point → ℝ}

include hq in
theorem good_piece (V L : Finset S) : Good T D (piece q x V L) :=
  (good_prod T D _ _ (fun v _ => good_not_R T D (hq v) (x v))).mul
    (good_prod T D _ _ (fun v _ => good_R T D (q v) (x v)))

include hq in
theorem good_partial (V : Finset S) (v₀ : S) (C : S → Bool) :
    Good T D (partialCut q x V v₀ C) := by
  apply good_sum
  intro L _
  split
  · exact good_piece T D hq x V L
  exact good_zero T D

include hq in
theorem good_partial_compl (V : Finset S) (v₀ : S) (C : S → Bool) :
    Good T D (1 - partialCut q x V v₀ C) := by
  rw [← piece_total q x V,partialCut,← Finset.sum_sub_distrib]
  apply good_sum
  intro L _
  split
  · rw [sub_self]; exact good_zero T D
  rw [sub_zero]; exact good_piece T D hq x V L

include hq in
theorem partial_contract (V : Finset S) (v₀ : S) (C : S → Bool) (hf : FiniteVec T f) :
    rootNorm T (applyOp T D (partialCut q x V v₀ C) f) ≤ rootNorm T f :=
  Real.sqrt_le_sqrt ((good_partial T D hq x V v₀ C).contraction
    (good_partial_compl T D hq x V v₀ C) hf)

variable [Fintype S]

include hq in
theorem Bcut_motion (v₀ : S) (C : S → Bool) (v : S) (hv : C v = false)
    (a : G) (hf : FiniteVec T f) :
    rootNorm T (shift T (D a) (applyOp T D (Bcut q x v₀ C) f) -
        applyOp T D (Bcut q x v₀ C) f) ≤
      rootNorm T (shift T (D a) (applyOp T D (R (q v) (x v)) f) -
        applyOp T D (R (q v) (x v)) f) := by
  rw [Bcut_factor q x v₀ C v hv, mul_comm,apply_mul,← apply_shift, ← map_sub]
  exact partial_contract T D hq x _ v₀ C
    (((apply_finite T D _ hf).shift _).sub (apply_finite T D _ hf))

theorem apply_Bcut (q : S → A → ℝ) (x : S → A → G) (v₀ : S) (C : S → Bool)
    (b : T.Point → ℝ) :
    applyOp T D (Bcut q x v₀ C) b =
      Signed.part T (fun v => applyOp T D (B q x v₀ v) b) C := by
  rw [Bcut, apply_sum, Signed.part]
  apply Finset.sum_congr rfl
  intro i _
  cases C i <;> simp

include hq in
theorem Bcut_contract (v₀ : S) (C : S → Bool) (hf : FiniteVec T f) :
    rootNorm T (applyOp T D (Bcut q x v₀ C) f) ≤ rootNorm T f := by
  rw [Bcut_eq]
  exact partial_contract T D hq x _ v₀ C hf

include hq in
theorem Bcut_sq (v₀ : S) (C : S → Bool) (hf : FiniteVec T f) :
    sqNorm T (applyOp T D (Bcut q x v₀ C) f) ≤
      ∑ L : Finset S, if groupAt v₀ C L then form T D (W q x L) f else 0 := by
  rw [Bcut_eq]
  apply ((good_partial T D hq x _ v₀ C).sq_le
    (good_partial_compl T D hq x _ v₀ C) hf).trans_eq
  rw [partialCut,Finset.powerset_univ,form_sum T D _ _ hf]
  refine Finset.sum_congr rfl fun L _ => ?_
  by_cases h : groupAt v₀ C L
  · rw [if_pos h,if_pos h,W_eq]
  rw [if_neg h,if_neg h,form_zero]

variable [Fintype J]

include hq in
theorem Bcut_disjoint (v₀ : S) (C : J → S → Bool)
    (hd : ∀ i j v, C i v = true → C j v = true → i = j)
    (f : T.Point → ℝ) (hf : FiniteVec T f) :
    ∑ j, sqNorm T (applyOp T D (Bcut q x v₀ (C j)) f) ≤ sqNorm T f := by
  refine le_trans (Finset.sum_le_sum (s := Finset.univ)
      (fun j _ => Bcut_sq T D hq x v₀ (C j) hf)) ?_
  rw [Finset.sum_comm]
  have total : ∑ L : Finset S, form T D (W q x L) f = sqNorm T f := by
    rw [← form_sum T D _ _ hf, W_total, form_one]
  refine le_trans ?_ total.le
  apply Finset.sum_le_sum
  intro L _
  by_cases any : ∃ j, groupAt v₀ (C j) L
  · obtain ⟨j,hj⟩ := any
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _),if_pos hj]
    intro i _ ne
    exact if_neg (fun hi => ne (group_disjoint v₀ C hd L hi hj))
  push Not at any
  simp only [if_neg (any _), Finset.sum_const_zero]
  exact (good_piece T D hq x Finset.univ L).psd _ hf

include hq in
theorem B_sum_sq (v₀ : S) (hf : FiniteVec T f) :
    ∑ v, sqNorm T (applyOp T D (B q x v₀ v) f) ≤ sqNorm T f := by
  have e := Bcut_disjoint T D hq x v₀
    (fun i v => decide (i=v))
    (fun i j v hi hj => (of_decide_eq_true hi).trans (of_decide_eq_true hj).symm) f hf
  simpa only [Bcut_single] using e

#print axioms Bcut_motion
#print axioms Bcut_disjoint
#print axioms B_sum_sq
#print axioms apply_Bcut

end ConcreteF.TriEnergy.Spectral
