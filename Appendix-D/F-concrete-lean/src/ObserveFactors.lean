import ObserveThree

/-! A half-step of an average controls the mean squared displacement. -/
open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.TriEnergy.Spectral
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 700000
variable {k G A : Type*} [Field k] [CommGroup G] [Fintype A] {T : Table k}
    (D : G →* Posn k) {q : A → ℝ} {f : T.Point → ℝ}

def Contracts (T : Table k) (D : G →* Posn k) (B : Op G) :=
  ∀ f, FiniteVec T f → rootNorm T (applyOp T D B f) ≤ rootNorm T f

variable {D} {B C : Op G}

theorem Contracts.mul (h : Contracts T D B) (j : Contracts T D C) :
    Contracts T D (B*C) := by
  intro v hv
  rw [apply_mul]
  exact (h _ (apply_finite T D _ hv)).trans (j _ hv)

theorem contracts_one : Contracts T D 1 := by
  intro v _
  rw [apply_one]

theorem Contracts.pow (h : Contracts T D B) (n : ℕ) : Contracts T D (B^n) := by
  induction n with
  | zero => rw [pow_zero]; exact contracts_one
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem contracts_prod {I : Type*} (s : Finset I) {u : I → Op G}
    (h : ∀ i ∈ s, Contracts T D (u i)) : Contracts T D (∏ i ∈ s, u i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact contracts_one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

def Factor (T : Table k) (D : G →* Posn k) (B C : Op G) :=
  ∃ M, Contracts T D M ∧ B = C*M

theorem Factor.more (a : Factor T D B C) {H : Op G} (h : Contracts T D H) :
    Factor T D (B*H) C := by
  obtain ⟨m,hm,eq⟩ := a
  exact ⟨m*H,hm.mul h,by rw [eq,mul_assoc]⟩

theorem Factor.control (hq : IsLaw q) (hf : FiniteVec T f)
    {x : A → G} {n : ℕ} (a : Factor T D B (half q x ^ n)) :
    variation T D q x (applyOp T D B f) ≤ 4/(n+1:ℝ)*sqNorm T f := by
  obtain ⟨m,hm,rfl⟩ := a
  rw [apply_mul]
  refine (power_error D hq x (apply_finite T D m hf) n).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [←rootNorm_sq,←rootNorm_sq]
  exact pow_le_pow_left₀ (rootNorm_nn _ _) (hm _ hf) _

#print axioms Factor.control
end ConcreteF.Windows.Observe
