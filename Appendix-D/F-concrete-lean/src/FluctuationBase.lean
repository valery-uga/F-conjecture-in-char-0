import FRMomEnergyLaw

/-!
# Conditional product spaces for the finite fluctuation estimate

The scalar laws can vary with the base point, and the base mass can have
total less than one. Every probability and norm is a finite sum. The
Euclidean realization multiplies each entry by a square root, so it
also handles zero probabilities.
-/
open scoped BigOperators Classical RealInnerProductSpace
open ConcreteF.Final ConcreteF.TriEnergy
open RationalSections.FourShifts
open Finset Function
noncomputable section
namespace ConcreteF.Fluct

universe u v w
variable {B : Type u} {I : Type v} {S : I → Type w}
  [Fintype B] [Fintype I] [∀ i, Fintype (S i)]

abbrev Sample (S : I → Type w) := (i : I) → S i
abbrev ScalarLaws (B : Type u) (S : I → Type w) := B → (i : I) → S i → ℝ
abbrev Obs (B : Type u) (S : I → Type w) := B → Sample S → ℝ

variable (q : ScalarLaws B S)

def density (b : B) (s : Sample S) := ∏ i, q b i (s i)

def avg (i : I) (f : Obs B S) : Obs B S :=
  fun b s => wgt (q b i) (fun a => f b (update s i a))

variable (μ : B → ℝ)

def integral (f : Obs B S) := wgt μ (fun b => wgt (density q b) (f b))
def n2 (f : Obs B S) := integral q μ (fun b s => (f b s)^2)

omit [Fintype B] in
theorem law (hq : ∀ b i, IsLaw (q b i)) (b : B) : IsLaw (density q b) where
  nn s := prod_nonneg (fun i _ => (hq b i).nn _)
  total := by
    rw [show (∑ s, density q b s) = ∏ i, ∑ a, q b i a from
      (Fintype.prod_sum (κ := S) (q b)).symm]
    exact prod_eq_one fun i _ => (hq b i).total

abbrev V (B : Type u) (S : I → Type w) := EuclideanSpace ℝ (B × Sample S)

def kappa (b : B) (s : Sample S) := Real.sqrt (μ b) * ∏ i, Real.sqrt (q b i (s i))

def embed : Obs B S →ₗ[ℝ] V B S where
  toFun f := WithLp.toLp 2 (fun z => kappa q μ z.1 z.2 * f z.1 z.2)
  map_add' f g := by
    apply PiLp.ext
    intro z
    exact mul_add _ _ _
  map_smul' a f := by
    apply PiLp.ext
    intro z
    exact mul_left_comm _ _ _

omit [Fintype B] [∀ i, Fintype (S i)] in
theorem embed_apply (f : Obs B S) (b : B) (s : Sample S) :
    embed q μ f (b,s) = kappa q μ b s * f b s := rfl

omit [Fintype B] in
theorem kappa_sq (hq : ∀ b i, IsLaw (q b i)) (hμ : ∀ b, 0 ≤ μ b) (b : B) (s : Sample S) :
    kappa q μ b s ^ 2 = μ b * density q b s := by
  rw [kappa,mul_pow,Real.sq_sqrt (hμ b),← Finset.prod_pow]
  exact congrArg (μ b * ·) (prod_congr rfl fun i _ => Real.sq_sqrt ((hq b i).nn _))

theorem embed_inner (hq : ∀ b i, IsLaw (q b i)) (hμ : ∀ b, 0 ≤ μ b) (f g : Obs B S) :
    ⟪embed q μ f, embed q μ g⟫ = integral q μ (fun b s => f b s * g b s) := by
  rw [PiLp.inner_apply,Fintype.sum_prod_type,integral,wgt]
  refine sum_congr rfl fun b _ => ?_
  rw [wgt,Finset.mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [Real.inner_apply,embed_apply,embed_apply]
  linear_combination f b s * g b s * kappa_sq q μ hq hμ b s

theorem embed_norm (hq : ∀ b i, IsLaw (q b i)) (hμ : ∀ b, 0 ≤ μ b) (f : Obs B S) :
    ‖embed q μ f‖^2 = n2 q μ f := by
  rw [← real_inner_self_eq_norm_sq, embed_inner q μ hq hμ]
  simp only [n2,sq]

/-- The coordinate average conjugated by the square root of the density. -/
def coord (i : I) : Module.End ℝ (V B S) where
  toFun f := WithLp.toLp 2 (fun z =>
    Real.sqrt (q z.1 i (z.2 i)) * ∑ a, Real.sqrt (q z.1 i a) * f (z.1,update z.2 i a))
  map_add' f g := by
    apply PiLp.ext
    intro z
    simp only [PiLp.add_apply,mul_add,sum_add_distrib]
  map_smul' a f := by
    apply PiLp.ext
    intro z
    simp only [PiLp.smul_apply,RingHom.id_apply,smul_eq_mul]
    simp only [Finset.mul_sum]
    apply sum_congr rfl
    intro x _
    ring

omit [Fintype B] [Fintype I] in
theorem coord_apply (i : I) (f : V B S) (b : B) (s : Sample S) :
    coord q i f (b,s) =
      Real.sqrt (q b i (s i)) * ∑ a, Real.sqrt (q b i a) * f (b,update s i a) := rfl

theorem update_swap (i : I) (F : Sample S → S i → ℝ) :
    (∑ s, ∑ a, F s a) = ∑ s, ∑ a, F (update s i a) (s i) := by
  let t (x : Sample S × S i) : Sample S × S i := (update x.1 i x.2,x.1 i)
  have ht : Involutive t := by
    rintro ⟨s,a⟩
    simp [t]
  let e : Equiv.Perm (Sample S × S i) := ⟨t,t,ht,ht⟩
  rw [← Fintype.sum_prod_type' (fun s a => F s a),
      ← Fintype.sum_prod_type' (fun s a => F (update s i a) (s i))]
  exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm

theorem coord_adj (i : I) (f g : V B S) :
    ⟪coord q i f,g⟫ = ⟪f,coord q i g⟫ := by
  rw [PiLp.inner_apply,PiLp.inner_apply,Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine sum_congr rfl fun b _ => ?_
  simp only [Real.inner_apply,coord_apply,mul_sum,sum_mul]
  rw [update_swap i (fun s a => Real.sqrt (q b i (s i)) *
    (Real.sqrt (q b i a) * f (b,update s i a)) * g (b,s))]
  refine sum_congr rfl fun s _ => sum_congr rfl fun a _ => ?_
  simp only [update_self,update_idem,update_eq_self]
  ring

omit [Fintype B] [Fintype I] in
theorem coord_idem (hq : ∀ b i, IsLaw (q b i)) (i : I) (f : V B S) :
    coord q i (coord q i f) = coord q i f := by
  apply PiLp.ext
  rintro ⟨b,s⟩
  simp only [coord_apply,update_self,update_idem]
  congr 1
  let a := ∑ t, Real.sqrt (q b i t) * f (b,update s i t)
  calc
    _ = ∑ t, q b i t * a := by
      refine sum_congr rfl fun t _ => ?_
      rw [← mul_assoc,← sq,Real.sq_sqrt ((hq b i).nn t)]
    _ = _ := (hq b i).const a

omit [Fintype B] [Fintype I] in
theorem coord_commute (i j : I) (f : V B S) :
    coord q i (coord q j f) = coord q j (coord q i f) := by
  by_cases h : i = j
  · rw [h]
  apply PiLp.ext
  rintro ⟨b,s⟩
  simp only [coord_apply,update_of_ne h,update_of_ne (Ne.symm h),mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun c _ => by
    rw [update_comm h]; ring

def system (hq : ∀ b i, IsLaw (q b i)) : System I (V B S) where
  P := coord q
  adj := coord_adj q
  idem := coord_idem q hq
  commute := coord_commute q

omit [Fintype B] [∀ i, Fintype (S i)] in
theorem kappa_update (b : B) (s : Sample S) (i : I) (a : S i) :
    kappa q μ b (update s i a) =
      Real.sqrt (μ b) * (Real.sqrt (q b i a) *
        ∏ j ∈ univ.erase i, Real.sqrt (q b j (s j))) := by
  unfold kappa
  rw [← mul_prod_erase _ _ (mem_univ i),update_self]
  congr 2
  refine prod_congr rfl fun j h => ?_
  rw [update_of_ne (mem_erase.mp h).1]

omit [Fintype B] in
theorem coord_embed (hq : ∀ b i, IsLaw (q b i)) (i : I) (f : Obs B S) :
    coord q i (embed q μ f) = embed q μ (avg q i f) := by
  apply PiLp.ext
  rintro ⟨b,s⟩
  rw [coord_apply,embed_apply,avg,wgt,mul_sum,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [embed_apply,kappa_update]
  unfold kappa
  rw [← mul_prod_erase _ _ (mem_univ i)]
  linear_combination Real.sqrt (μ b) * Real.sqrt (q b i (s i)) *
    (∏ j ∈ univ.erase i, Real.sqrt (q b j (s j))) * f b (update s i a) *
    Real.sq_sqrt ((hq b i).nn a)

#print axioms system
#print axioms coord_embed
end ConcreteF.Fluct
