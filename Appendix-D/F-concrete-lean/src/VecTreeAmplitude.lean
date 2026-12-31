import VecTreePower

/-!
# The independent power differences at every step

Each stage adjoins two independent uniform words in the generators
with the next prescribed length. The old word is retained. The resulting
operator is exactly the previous average followed by the new positive
contraction.
-/
open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.TriEnergy.Spectral
noncomputable section
namespace ConcreteF.TriEnergy.Tree

universe u
variable {G A B U : Type*} [CommGroup G] [Fintype A] [Fintype B] [Fintype U]

theorem tensor_P (p : A → ℝ) (q : B → ℝ) (x : A → G) (y : B → G) :
    P (tensor p q) (fun z => x z.1 * y z.2) = P p x * P q y := by
  rw [P,Fintype.sum_prod_type,P,P,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [tensor,atom_mul,smul_mul_assoc,mul_smul_comm,mul_smul]

/-- This recursive product is finite even when the lengths grow rapidly. -/
def Amp (U : Type u) (L : ℕ → ℕ) : ℕ → Type u
  | 0 => PUnit
  | n+1 => ((U → Fin (L n)) × (U → Fin (L n))) × Amp U L n

instance ampFintype (U : Type*) [Fintype U] (L : ℕ → ℕ) : (n : ℕ) → Fintype (Amp U L n)
  | 0 => (inferInstance : Fintype PUnit)
  | n+1 =>
    let _ : Fintype (Amp U L n) := ampFintype U L n
    (inferInstance : Fintype (((U → Fin (L n)) × (U → Fin (L n))) × Amp U L n))

def ampLaw (U : Type*) [Fintype U] (L : ℕ → ℕ) : (n : ℕ) → Amp U L n → ℝ
  | 0 => fun _ => 1
  | n+1 => tensor (tensor (powerLaw U (L n)) (powerLaw U (L n))) (ampLaw U L n)

def ampWord (g : U → G) (L : ℕ → ℕ) : (n : ℕ) → Amp U L n → G
  | 0 => fun _ => 1
  | n+1 => fun a =>
    let z : ((U → Fin (L n)) × (U → Fin (L n))) × Amp U L n := a
    ((powerWord g (L n) z.1.1)⁻¹ * powerWord g (L n) z.1.2) * ampWord g L n z.2

theorem ampLaw_law (U : Type*) [Fintype U] {L : ℕ → ℕ} (h : ∀ n, 0 < L n)
    (n : ℕ) : IsLaw (ampLaw U L n) := by
  induction n with
  | zero =>
    change IsLaw (fun _ : PUnit => (1:ℝ))
    exact ⟨fun _ => zero_le_one, by simp⟩
  | succ n ih =>
    have a := powerLaw_law U (h n)
    exact tensor_law (tensor_law a a) ih

variable {k : Type*} [Field k] {T : Table k} {L : ℕ → ℕ} {f : T.Point → ℝ}

def stage (g : U → G) (L : ℕ → ℕ) (n : ℕ) : Op G :=
  P (ampLaw U L n) (ampWord g L n)

theorem stage_step (g : U → G) (L : ℕ → ℕ) (n : ℕ) :
    stage g L (n+1) = fresh g (L n) * stage g L n := by
  let y := powerWord g (L n)
  let q := powerLaw U (L n)
  change P (tensor (tensor q q) (ampLaw U L n))
    (fun z => ((y z.1.1)⁻¹ * y z.1.2) * ampWord g L n z.2) = _
  rw [tensor_P (tensor q q) (ampLaw U L n) (fun z => (y z.1)⁻¹ * y z.2) (ampWord g L n),
    tensor_P q q (fun a => (y a)⁻¹) y]
  rfl

theorem stage_bound (D : G →* Posn k) (g : U → G)
    (h : ∀ n, 0 < L n) (hf : FiniteVec T f) (n : ℕ) :
    rootNorm T (applyOp T D (stage g L n) f) ≤ rootNorm T f :=
  rootNorm_P T D (ampLaw_law U h n) _ hf

theorem stage_residual (D : G →* Posn k) (g : U → G)
    (h : ∀ n, 0 < L n) (hf : FiniteVec T f) (n : ℕ) :
    sqNorm T (applyOp T D (stage g L n) f - applyOp T D (stage g L (n+1)) f) ≤
      sqNorm T (applyOp T D (stage g L n) f) - sqNorm T (applyOp T D (stage g L (n+1)) f) := by
  rw [stage_step,apply_mul]
  exact fresh_residual D (apply_finite _ _ _ hf) (h n) g

theorem stage_power (D : G →* Posn k) (g : U → G)
    (h : ∀ n, 0 < L n) (hf : FiniteVec T f) (size : rootNorm T f ≤ 1)
    (n : ℕ) (a : U) (j : ℕ) :
    let b := applyOp T D (stage g L (n+1)) f
    rootNorm T (shift T (D (g a ^ j)) b - b) ≤ 2*j/(L n:ℝ) := by
  dsimp only
  rw [stage_step,apply_mul]
  exact fresh_power D (apply_finite _ _ _ hf) ((stage_bound D g h hf n).trans size)
    (h n) g a j

#print axioms stage_step
#print axioms stage_power
#print axioms stage_residual
end ConcreteF.TriEnergy.Tree
