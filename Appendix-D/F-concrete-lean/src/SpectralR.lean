import SpectralDefs
import VecBasicMix

/-!
# Adjoint relation and contraction for a finite shift average

The comparison uses direct sums of the point weights. No analytic
completion or spectral theorem is required.
-/
open scoped Classical BigOperators
open ConcreteF.Final
noncomputable section
namespace ConcreteF.TriEnergy.Spectral

variable {k G A : Type*} [Field k] [CommGroup G] (T : Table k) (D : G →* Posn k)
    [Fintype A] {q : A → ℝ} {f g : T.Point → ℝ}

theorem adjoint_P (q : A → ℝ) (x : A → G)
    (hf : FiniteVec T f) (hg : FiniteVec T g) :
    pair T (applyOp T D (P q (fun a => (x a)⁻¹)) f) g =
      pair T f (applyOp T D (P q x) g) := by
  simp only [apply_P,map_inv]
  rw [pair_mix_left T q (fun a => hf.shift (D (x a))⁻¹),
    pair_mix_right T f q (fun a => hg.shift (D (x a)))]
  exact wgt_congr q (fun a => (pair_shift_right T _ _ _).symm)

theorem pair_R (q : A → ℝ) (x : A → G)
    (hf : FiniteVec T f) (hg : FiniteVec T g) :
    pair T (applyOp T D (R q x) f) g =
      pair T (applyOp T D (P q x) f) (applyOp T D (P q x) g) := by
  rw [R,apply_mul,adjoint_P T D q x (apply_finite T D _ hf) hg]

theorem rootNorm_P (hq : IsLaw q) (x : A → G) (hf : FiniteVec T f) :
    rootNorm T (applyOp T D (P q x) f) ≤ rootNorm T f := by
  rw [apply_P]
  exact rootNorm_mix_shift_le T hq (fun a => D (x a)) hf

theorem rootNorm_R (hq : IsLaw q) (x : A → G) (hf : FiniteVec T f) :
    rootNorm T (applyOp T D (R q x) f) ≤ rootNorm T f := by
  rw [R,apply_mul]
  exact (rootNorm_P T D hq _ (apply_finite T D _ hf)).trans (rootNorm_P T D hq _ hf)

theorem sqNorm_P (hq : IsLaw q) (x : A → G) (hf : FiniteVec T f) :
    sqNorm T (applyOp T D (P q x) f) ≤ sqNorm T f := by
  rw [← rootNorm_sq,← rootNorm_sq]
  exact pow_le_pow_left₀ (rootNorm_nn _ _) (rootNorm_P T D hq x hf) _

theorem sqNorm_R_pair (hq : IsLaw q) (x : A → G) (hf : FiniteVec T f) :
    sqNorm T (applyOp T D (R q x) f) ≤ pair T (applyOp T D (R q x) f) f := by
  rw [pair_R T D q x hf hf, pair_self,R,apply_mul]
  exact sqNorm_P T D hq _ (apply_finite T D _ hf)

theorem residual_R (hq : IsLaw q) (x : A → G) (hf : FiniteVec T f) :
    sqNorm T (f - applyOp T D (R q x) f) ≤
      sqNorm T f - sqNorm T (applyOp T D (R q x) f) := by
  rw [sqNorm_sub T hf (apply_finite T D _ hf)]
  linarith only [pair_comm T (applyOp T D (R q x) f) f, sqNorm_R_pair T D hq x hf]

#print axioms pair_R
#print axioms rootNorm_R
#print axioms residual_R
end ConcreteF.TriEnergy.Spectral
