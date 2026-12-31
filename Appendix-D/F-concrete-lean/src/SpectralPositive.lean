import SpectralR
import SpectralPieces

/-!
# Positivity in the commutative ring of finite averages

A symmetric operator is called admissible here if multiplication by
it preserves nonnegative quadratic forms. The assertion for 1 − R
is the identity for the mean square deviation in the quadratic form.
-/

open scoped Classical BigOperators
open ConcreteF.Final
noncomputable section
namespace ConcreteF.TriEnergy.Spectral

variable {k G A S : Type*} [Field k] [CommGroup G] (T : Table k) (D : G →* Posn k)

def form (L : Op G) (f : T.Point → ℝ) := pair T (applyOp T D L f) f

def PSD (L : Op G) := ∀ f : T.Point → ℝ, FiniteVec T f → 0 ≤ form T D L f

structure Good (L : Op G) : Prop where
  symm : ∀ f g : T.Point → ℝ, FiniteVec T f → FiniteVec T g →
    pair T (applyOp T D L f) g = pair T f (applyOp T D L g)
  positive : ∀ M : Op G, PSD T D M → PSD T D (L*M)

variable {M N : Op G} {f : T.Point → ℝ}

theorem form_one (f : T.Point → ℝ) : form T D 1 f = sqNorm T f := by
  rw [form,apply_one,pair_self]

theorem form_zero (f : T.Point → ℝ) : form T D 0 f = 0 := by
  rw [form,map_zero,LinearMap.zero_apply,pair_zero_left]

theorem form_add (M N : Op G) (hf : FiniteVec T f) :
    form T D (M+N) f = form T D M f + form T D N f := by
  rw [form,map_add,LinearMap.add_apply,
    pair_add_left T (apply_finite T D _ hf) (apply_finite T D _ hf)]
  rfl

theorem form_sub (M N : Op G) (hf : FiniteVec T f) :
    form T D (M-N) f = form T D M f - form T D N f := by
  rw [form,map_sub,LinearMap.sub_apply,
    pair_sub_left T (apply_finite T D _ hf) (apply_finite T D _ hf)]
  rfl

theorem form_smul (c : ℝ) (M : Op G) (f : T.Point → ℝ) :
    form T D (c • M) f = c * form T D M f := by
  rw [form,map_smul,LinearMap.smul_apply,pair_smul_left]
  rfl

theorem form_sum (L : Finset S) (x : S → Op G) (hf : FiniteVec T f) :
    form T D (∑ v ∈ L, x v) f = ∑ v ∈ L, form T D (x v) f := by
  rw [form,apply_sum,pair_sum_left T L (fun _ => apply_finite T D _ hf)]
  rfl

theorem psd_one : PSD T D 1 := by
  intro g _
  rw [form_one]
  exact sqNorm_nn _ _

theorem good_one : Good T D 1 where
  symm f g _ _ := by rw [apply_one,apply_one]
  positive M hM := by rw [one_mul]; exact hM

theorem good_zero : Good T D 0 where
  symm f g _ _ := by
    rw [map_zero,LinearMap.zero_apply,LinearMap.zero_apply,pair_zero_left,pair_zero_right]
  positive M _ := by
    rw [zero_mul]
    intro g _
    exact (form_zero T D g).symm.le

variable {T D}

theorem Good.psd (h : Good T D M) : PSD T D M := by
  simpa only [mul_one] using h.positive _ (psd_one T D)

theorem Good.add (h : Good T D M) (h' : Good T D N) : Good T D (M+N) where
  symm f g hf hg := by
    rw [map_add,LinearMap.add_apply,LinearMap.add_apply,
      pair_add_left T (apply_finite T D _ hf) (apply_finite T D _ hf),
      pair_add_right T f (apply_finite T D _ hg) (apply_finite T D _ hg),
      h.symm f g hf hg,h'.symm f g hf hg]
  positive K hK := by
    rw [add_mul]
    intro f hf
    rw [form_add T D _ _ hf]
    exact add_nonneg (h.positive _ hK _ hf) (h'.positive _ hK _ hf)

theorem Good.mul (h : Good T D M) (h' : Good T D N) : Good T D (M*N) where
  symm f g hf hg := by
    rw [apply_mul,apply_mul,h.symm _ _ (apply_finite T D N hf) hg,
      h'.symm _ _ hf (apply_finite T D M hg),apply_comm T D N M]
  positive K hK := by
    rw [mul_assoc]
    exact h.positive _ (h'.positive _ hK)

theorem Good.sq_le (h : Good T D M) (no : Good T D (1-M)) (hf : FiniteVec T f) :
    sqNorm T (applyOp T D M f) ≤ form T D M f := by
  have e := (no.mul h).psd _ hf
  rw [sub_mul,one_mul,form_sub T D _ _ hf] at e
  have t : form T D (M*M) f = sqNorm T (applyOp T D M f) := by
    rw [form,apply_mul,h.symm _ _ (apply_finite T D _ hf) hf,pair_self]
  exact t.ge.trans (sub_nonneg.mp e)

theorem Good.contraction (h : Good T D M) (no : Good T D (1-M)) (hf : FiniteVec T f) :
    sqNorm T (applyOp T D M f) ≤ sqNorm T f := by
  have e := no.psd _ hf
  rw [form_sub T D _ _ hf,form_one] at e
  exact (h.sq_le no hf).trans (sub_nonneg.mp e)

variable (T D)
theorem good_sum (L : Finset S) (x : S → Op G) (hx : ∀ v ∈ L, Good T D (x v)) :
    Good T D (∑ v ∈ L, x v) := by
  induction L using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact good_zero _ _
  | @insert v L hv ih =>
    rw [Finset.sum_insert hv]
    exact (hx v (Finset.mem_insert_self _ _)).add
      (ih (fun u hu => hx u (Finset.mem_insert_of_mem hu)))

theorem good_prod (L : Finset S) (x : S → Op G) (hx : ∀ v ∈ L, Good T D (x v)) :
    Good T D (∏ v ∈ L, x v) := by
  induction L using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact good_one _ _
  | @insert v L hv ih =>
    rw [Finset.prod_insert hv]
    exact (hx v (Finset.mem_insert_self _ _)).mul
      (ih (fun u hu => hx u (Finset.mem_insert_of_mem hu)))

variable [Fintype A] {q : A → ℝ}

theorem form_R_mul (q : A → ℝ) (x : A → G) (M : Op G) (hf : FiniteVec T f) :
    form T D (R q x*M) f = form T D M (applyOp T D (P q x) f) := by
  rw [form,apply_mul,pair_R T D _ _ (apply_finite T D _ hf) hf,apply_comm,form]

theorem good_R (q : A → ℝ) (x : A → G) : Good T D (R q x) where
  symm f g hf hg := by
    rw [pair_R _ _ _ _ hf hg,pair_comm T f,pair_R _ _ _ _ hg hf,pair_comm]
  positive M hM := by
    intro f hf
    rw [form_R_mul T D _ _ _ hf]
    exact hM _ (apply_finite _ _ _ hf)

private theorem wgt_sub (q f g : A → ℝ) :
    wgt q (fun a => f a - g a) = wgt q f - wgt q g := by
  simp only [wgt,mul_sub,Finset.sum_sub_distrib]

theorem psd_contract (hq : IsLaw q) (x : A → G) (hM : PSD T D M)
    (hf : FiniteVec T f) :
    form T D M (applyOp T D (P q x) f) ≤ form T D M f := by
  let g := applyOp T D (P q x) f
  have hg : FiniteVec T g := apply_finite _ _ _ hf
  let v := fun a => shift T (D (x a)) f
  have hv (a) : FiniteVec T (v a) := hf.shift _
  have hv' (a) : FiniteVec T (applyOp T D M (v a)) := apply_finite _ _ _ (hv a)
  have t (a) :
      0 ≤ form T D M f - pair T (applyOp T D M g) (v a) -
        pair T (applyOp T D M (v a)) g + form T D M g := by
    have p := hM _ ((hv a).sub hg)
    rw [form,map_sub,pair_sub_left T (hv' a) (apply_finite T D M hg),
      pair_sub_right T _ (hv a) hg,pair_sub_right T _ (hv a) hg] at p
    have e : pair T (applyOp T D M (v a)) (v a) = form T D M f := by
      rw [show v a = shift T (D (x a)) f from rfl,apply_shift,pair_shift,form]
    rw [e] at p
    unfold form at *
    linarith only [p]
  have h1 : mix T q v = g := (apply_P _ _ _ _ _).symm
  have h2 : mix T q (fun a => applyOp T D M (v a)) = applyOp T D M g := by
    rw [show g = applyOp T D (P q x) f by rfl,apply_comm T D M (P q x),apply_P]
    simp only [v,apply_shift]
  have bound := wgt_nn hq.nn t
  rw [wgt_add,wgt_sub,wgt_sub,hq.const,hq.const,← pair_mix_right T _ q hv,
    ← pair_mix_left T q hv',h1,h2] at bound
  change form T D M g ≤ _
  unfold form at *
  linarith only [bound]

theorem good_not_R (hq : IsLaw q) (x : A → G) : Good T D (1-R q x) where
  symm f g hf hg := by
    rw [map_sub,LinearMap.sub_apply,LinearMap.sub_apply,map_one,Module.End.one_apply,
      Module.End.one_apply,pair_sub_left T hf (apply_finite T D _ hf),
      pair_sub_right T _ hg (apply_finite T D _ hg),(good_R T D q x).symm _ _ hf hg]
  positive M hM := by
    rw [sub_mul,one_mul]
    intro f hf
    rw [form_sub T D _ _ hf,form_R_mul T D _ _ _ hf]
    exact sub_nonneg.mpr (psd_contract T D hq x hM hf)

#print axioms Good.sq_le
#print axioms good_R
#print axioms good_not_R
end ConcreteF.TriEnergy.Spectral
