import SpectralCut

/-!
# Energy comparison and the signed decomposition

The coefficient of a term W_L with two or more indices in the difference
of the two experiments is at least 2/9. Terms with zero or one index have
coefficient zero. This gives the factor 9/2 in the remainder bound.
-/

open scoped Classical BigOperators
open ConcreteF.Final
noncomputable section
namespace ConcreteF.TriEnergy.Spectral

variable {G A S : Type*} [CommGroup G] [Fintype A] [Fintype S]

def independentOp (q : S → A → ℝ) (x : S → A → G) : Op G :=
  ∏ v : S, ((1/3 : ℝ) • (1 : Op G) + (2/3 : ℝ) • R (q v) (x v))

theorem independent_K (q : S → A → ℝ) (x : S → A → G) :
    independentOp q x = ∑ L : Finset S,
      ((1/3:ℝ)^L.card * (2/3:ℝ)^(Fintype.card S - L.card)) • K q x L := by
  rw [independentOp,Finset.prod_add,Finset.powerset_univ]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [Finset.prod_smul,Finset.prod_smul,Finset.prod_const,Finset.prod_const,
      one_pow,Finset.prod_const,Finset.card_sdiff_of_subset (Finset.subset_univ L),Finset.card_univ]
  rw [smul_mul_assoc,one_mul,smul_smul]
  rfl

theorem independent_W (q : S → A → ℝ) (x : S → A → G) :
    independentOp q x = ∑ L : Finset S, ((1/3:ℝ)^L.card) • W q x L := by
  have eq (v : S) :
      (1/3 : ℝ) • (1 : Op G) + (2/3 : ℝ) • R (q v) (x v) =
        (1/3 : ℝ) • (1 - R (q v) (x v)) + R (q v) (x v) := by
    rw [smul_sub,sub_add_eq_add_sub,add_sub_assoc]
    congr 1
    rw [show (2/3:ℝ) = 1-1/3 by norm_num,sub_smul,one_smul]
  unfold independentOp
  simp_rw [eq]
  rw [Finset.prod_add,Finset.powerset_univ]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [Finset.prod_smul,Finset.prod_const,smul_mul_assoc]
  rfl

variable {k : Type*} [Field k] (T : Table k) (D : G →* Posn k)
    {q : S → A → ℝ} (hq : ∀ v, IsLaw (q v)) (x : S → A → G)
    {f : T.Point → ℝ}

theorem Qind_W (q : S → A → ℝ) (hf : FiniteVec T f) :
    Qind T D q x f = ∑ L : Finset S, ((1/3:ℝ)^L.card) * form T D (W q x L) f := by
  apply Eq.trans (b := form T D (independentOp q x) f)
  · rw [independent_K,form_sum T D _ _ hf]
    simp only [form_smul]
    rfl
  rw [independent_W,form_sum T D _ _ hf]
  simp only [form_smul]

theorem Qsame_W (q : S → A → ℝ) (hf : FiniteVec T f) :
    Qsame T D q x f = ∑ L : Finset S, ((1/3:ℝ) * form T D (W q x L) f +
      if L = ∅ then (2/3:ℝ)*form T D (W q x L) f else 0) := by
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← form_sum T D _ _ hf,W_total,form_one,
      Finset.sum_ite_eq_of_mem' _ _ _ (Finset.mem_univ _)]
  simp [Qsame,W,form,pair_self]

omit [Fintype S] in
theorem coefficient (v₀ : S) (L : Finset S) (a : ℝ) (ha : 0 ≤ a) :
    a - (if groupAt v₀ (fun _ => true) L then a else 0) ≤
    9/2*((1/3*a + (if L = ∅ then 2/3*a else 0)) - (1/3)^L.card*a) := by
  by_cases em : L = ∅
  · subst L
    simp only [if_pos (show groupAt v₀ (fun _ => true) ∅ from .inl ⟨rfl,rfl⟩),
      if_true,Finset.card_empty,pow_zero]
    exact le_of_eq (by ring)
  rw [if_neg em]
  by_cases single : L.card = 1
  · have g : groupAt v₀ (fun _ => true) L := by
      obtain ⟨v,h⟩ := Finset.card_eq_one.mp single
      exact .inr ⟨v,h,rfl⟩
    rw [if_pos g,single,pow_one,add_zero,sub_self,sub_self,mul_zero]
  have hcard := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr em)
  have b : (1/3:ℝ)^L.card ≤ (1/3:ℝ)^2 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have t := mul_le_mul_of_nonneg_right b ha
  split <;> linarith only [t,ha]

include hq in
theorem weighted_gap (v₀ : S) (hf : FiniteVec T f) :
    form T D (1 - Bcut q x v₀ (fun _ => true)) f ≤
      9/2*(Qsame T D q x f - Qind T D q x f) := by
  rw [form_sub T D _ _ hf,Bcut_eq,partialCut,Finset.powerset_univ,
    form_sum T D _ _ hf,← show W q x = piece q x Finset.univ from rfl]
  have e : form T D 1 f = ∑ L : Finset S, form T D (W q x L) f :=
    by rw [← form_sum T D _ _ hf,W_total]
  rw [e,← Finset.sum_sub_distrib,Qsame_W T D x q hf,Qind_W T D x q hf,
    ← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro L _
  have a := coefficient v₀ L (form T D (W q x L) f)
    ((good_piece T D hq x Finset.univ L).psd _ hf)
  by_cases g : groupAt v₀ (fun _ => true) L
  · rw [if_pos g]
    rwa [if_pos g] at a
  rw [if_neg g,form_zero]
  rwa [if_neg g] at a

include hq in
theorem remainder_bound (v₀ : S) (hf : FiniteVec T f) :
    sqNorm T (f - ∑ v, applyOp T D (B q x v₀ v) f) ≤
      9/2*(Qsame T D q x f - Qind T D q x f) := by
  let C : S → Bool := fun _ => true
  have good : Good T D (1-Bcut q x v₀ C) := by
    rw [Bcut_eq]
    exact good_partial_compl T D hq x _ v₀ C
  have no : Good T D (1-(1-Bcut q x v₀ C)) := by
    rw [sub_sub_cancel,Bcut_eq]
    exact good_partial T D hq x _ v₀ C
  refine le_trans ?_ (weighted_gap T D hq x v₀ hf)
  have z := good.sq_le no hf
  rw [map_sub,LinearMap.sub_apply,apply_one,apply_Bcut] at z
  simpa only [Signed.part,C,if_true] using z

include hq in
theorem gap_nonnegative (v₀ : S) (hf : FiniteVec T f) :
    0 ≤ Qsame T D q x f - Qind T D q x f := by
  have h := (sqNorm_nn _ _).trans (remainder_bound T D hq x v₀ hf)
  linarith only [h]

#print axioms independent_K
#print axioms independent_W
#print axioms weighted_gap
#print axioms remainder_bound

end ConcreteF.TriEnergy.Spectral
