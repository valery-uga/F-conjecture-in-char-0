import VecTreeProducts

/-!
# The end terms of a finite uniform power average

The factor P and its adjoint use independent exponent draws. An interval
of L powers gives movement at most 2n/L under the nth power. The same
calculation applies inside an arbitrary product of the other averages.
-/

open scoped Classical BigOperators
open ConcreteF.Final
open ConcreteF.TriEnergy.Spectral
noncomputable section
namespace ConcreteF.TriEnergy.Tree

variable {k G U : Type*} [Field k] [CommGroup G] [Fintype U]
    {T : Table k} {f : T.Point → ℝ} {L : ℕ}

def equalLaw (L : ℕ) : Fin L → ℝ := fun _ => (L:ℝ)⁻¹

theorem equalLaw_law (hL : 0 < L) : IsLaw (equalLaw L) := by
  refine ⟨fun _ => inv_nonneg.mpr (Nat.cast_nonneg _),?_⟩
  simp only [equalLaw, Finset.sum_const, Finset.card_univ, Fintype.card_fin,nsmul_eq_mul]
  exact mul_inv_cancel₀ (by positivity)

def segment (a : G) (L : ℕ) := P (equalLaw L) (fun j => a^j.val)

theorem segment_end (a : G) (L : ℕ) :
    atom a * segment a L - segment a L = (L:ℝ)⁻¹ • (atom (a^L) - 1) := by
  have eq : segment a L = (L:ℝ)⁻¹ • ∑ i ∈ Finset.range L, atom (a^i) := by
    simp only [segment,P,equalLaw,← Finset.smul_sum]
    exact congrArg ((L:ℝ)⁻¹ • ·) (Fin.sum_univ_eq_sum_range (fun i => atom (a^i)) L)
  rw [eq,mul_smul_comm,← smul_sub,Finset.mul_sum,← Finset.sum_sub_distrib]
  congr 1
  have exp (i : ℕ) : atom a * atom (a^i) = atom (a^(i+1)) := by rw [pow_succ',atom_mul]
  simp_rw [exp]
  rw [Finset.sum_range_sub (fun i => atom (a^i)), pow_zero, atom_one]

theorem segment_norm (D : G →* Posn k) (hf : FiniteVec T f) (hL : 0 < L) (a : G) :
    rootNorm T (applyOp T D (segment a L) f) ≤ rootNorm T f :=
  rootNorm_P T D (equalLaw_law hL) _ hf

theorem segment_drift (D : G →* Posn k) (hf : FiniteVec T f) (size : rootNorm T f ≤ 1)
    (a : G) (L : ℕ) :
    rootNorm T (shift T (D a) (applyOp T D (segment a L) f) -
      applyOp T D (segment a L) f) ≤ 2/(L:ℝ) := by
  rw [← apply_atom, ← apply_mul, ← LinearMap.sub_apply, ← map_sub, segment_end,
    map_smul,LinearMap.smul_apply, map_sub, LinearMap.sub_apply,apply_atom,apply_one,
    rootNorm_smul,abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
  refine (rootNorm_sub_le T (hf.shift _) hf).trans ?_
  rw [rootNorm_shift]
  linarith only [size]

theorem shift_combine (D : G →* Posn k) (hf : FiniteVec T f) (a b : G) :
    rootNorm T (shift T (D (a*b)) f - f) ≤
    rootNorm T (shift T (D b) f - f) + rootNorm T (shift T (D a) f - f) := by
  rw [map_mul, shift_mul]
  refine (rootNorm_triangle T ((hf.shift _).shift _) (hf.shift (D a)) hf).trans_eq ?_
  rw [rootNorm_shift_sub]

theorem segment_power (D : G →* Posn k) (hf : FiniteVec T f) (size : rootNorm T f ≤ 1)
    (a : G) (L n : ℕ) :
    rootNorm T (shift T (D (a^n)) (applyOp T D (segment a L) f) -
      applyOp T D (segment a L) f) ≤ 2*n/(L:ℝ) := by
  induction n with
  | zero => simp [shift_one,rootNorm_zero]
  | succ n ih =>
    rw [pow_succ]
    refine (shift_combine D (apply_finite T D _ hf) _ _).trans
      ((add_le_add (segment_drift D hf size a _) ih).trans_eq ?_)
    push_cast
    ring

def powerLaw (U : Type*) [Fintype U] (L : ℕ) := prodLaw (fun _ : U => equalLaw L)

theorem powerLaw_law (U : Type*) [Fintype U] (hL : 0 < L) :
    IsLaw (powerLaw U L) := prodLaw_law fun _ => equalLaw_law hL

def powerWord (g : U → G) (L : ℕ) (a : U → Fin L) := ∏ v, g v ^ (a v).val

theorem powerWord_avg (g : U → G) (L : ℕ) :
    P (powerLaw U L) (powerWord g L) = ∏ v, segment (g v) L := by
  let F := fun (v : U) (a : Fin L) => atom (g v ^ a.val)
  have e (a : U → Fin L) : atom (powerWord g L a) = ∏ v, F v (a v) :=
    map_prod (MonoidAlgebra.of ℝ G) _ _
  unfold P
  simp_rw [e]
  exact opAvg_prod _ F

def fresh (g : U → G) (L : ℕ) := Spectral.R (powerLaw U L) (powerWord g L)

theorem fresh_norm (D : G →* Posn k) (hf : FiniteVec T f) (hL : 0 < L) (g : U → G) :
    rootNorm T (applyOp T D (fresh g L) f) ≤ rootNorm T f :=
  rootNorm_R T D (powerLaw_law U hL) _ hf

theorem fresh_residual (D : G →* Posn k) (hf : FiniteVec T f) (hL : 0 < L) (g : U → G) :
    sqNorm T (f - applyOp T D (fresh g L) f) ≤
      sqNorm T f - sqNorm T (applyOp T D (fresh g L) f) :=
  residual_R T D (powerLaw_law U hL) _ hf

omit [Fintype U] in
theorem segment_product_norm (D : G →* Posn k) (hf : FiniteVec T f) (hL : 0 < L)
    (g : U → G) (s : Finset U) :
    rootNorm T (applyOp T D (∏ v ∈ s, segment (g v) L) f) ≤ rootNorm T f := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty,apply_one]
  | @insert a s h ih =>
    rw [Finset.prod_insert h,apply_mul]
    exact (segment_norm D (apply_finite T D _ hf) hL _).trans ih

theorem fresh_power (D : G →* Posn k) (hf : FiniteVec T f)
    (size : rootNorm T f ≤ 1) (hL : 0 < L) (g : U → G) (v : U) (n : ℕ) :
    rootNorm T (shift T (D (g v ^ n)) (applyOp T D (fresh g L) f) -
      applyOp T D (fresh g L) f) ≤ 2*n/(L:ℝ) := by
  let H := P (powerLaw U L) (fun j => (powerWord g L j)⁻¹)
  let rem := ∏ u ∈ Finset.univ.erase v, segment (g u) L
  have eq : fresh g L = segment (g v) L * (rem * H) := by
    rw [fresh,Spectral.R,powerWord_avg,← mul_assoc,show
      segment (g v) L * rem = ∏ u, segment (g u) L from
        Finset.mul_prod_erase _ _ (Finset.mem_univ _)]
    exact mul_comm H _
  rw [eq,apply_mul]
  refine segment_power D (apply_finite T D _ hf) ?_ _ _ _
  rw [apply_mul]
  exact (segment_product_norm D (apply_finite T D H hf) hL g (Finset.univ.erase v)).trans
    ((rootNorm_P T D (powerLaw_law U hL) _ hf).trans size)

#print axioms segment_power
#print axioms fresh_power
#print axioms fresh_residual
end ConcreteF.TriEnergy.Tree
