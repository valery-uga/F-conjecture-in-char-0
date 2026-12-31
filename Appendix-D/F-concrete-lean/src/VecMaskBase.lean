import VecTreePair

/-!
# Order masks for the two arithmetic experiments

A tied sample receives a deterministic value. On a triple with exactly
two equal entries, cyclic rotation selects one of the three possible
positions. On a constant triple the first third of the levels is used.
-/
open scoped Classical BigOperators
open ConcreteF.Final
noncomputable section
namespace ConcreteF.TriEnergy.Tree

def wins {N : ℕ} (a b c : Fin (3*N)) : Prop :=
  (a > b ∧ c ≤ a) ∨ (a = b ∧ b = c ∧ a.val < N)

def mask {B S : Type*} [Fintype S] {N : ℕ}
    (rank : S → B → Fin (3*N)) (a b c : B) : Finset S :=
  Finset.univ.filter fun v => wins (rank v a) (rank v b) (rank v c)

def commonLevels (N : ℕ) : Fin (3*N) → ℝ := fun _ => (3*(N:ℝ))⁻¹

def separateLevels (S : Type*) [Fintype S] (N : ℕ) : (S → Fin (3*N)) → ℝ :=
  fun f => ∏ v, commonLevels N (f v)

theorem commonLevels_law {N : ℕ} (hN : 0 < N) : IsLaw (commonLevels N) := by
  constructor
  · intro a
    exact inv_nonneg.mpr (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
  simp only [commonLevels,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
  exact mul_inv_cancel₀ (by positivity)

theorem separateLevels_law (S : Type*) [Fintype S] {N : ℕ} (hN : 0 < N) :
    IsLaw (separateLevels S N) := by
  have h := commonLevels_law hN
  constructor
  · exact fun _ => Finset.prod_nonneg (fun _ _ => h.nn _)
  unfold separateLevels
  rw [← Fintype.prod_sum (κ := fun _ : S => Fin (3*N)) (fun _ a => commonLevels N a)]
  simp only [h.total, Finset.prod_const_one]

#print axioms commonLevels_law
#print axioms separateLevels_law
end ConcreteF.TriEnergy.Tree
