import SignedCutRates
import VecBasicCommon

/-! # Common averaging lemma on the weighted collection of all cuts -/

open scoped Classical BigOperators
open ConcreteF.Final
noncomputable section
namespace ConcreteF.TriEnergy.Signed

variable {k I : Type*} [Field k] [Fintype I] (T : Table k)
    {b g : T.Point → ℝ} {c : I → T.Point → ℝ}

def familyLen (I : Type*) [Fintype I] := Fintype.card (Idx I)

theorem common_at (Z P : ℕ → Finset (Posn k))
    (X : ℕ → Finset (Posn k)) (Y : I → Finset (Posn k)) (W : Cut I → Finset (Posn k))
    {N : ℕ} {ε ξ : ℝ} (he : 0 < ε) (he1 : ε ≤ 1) (hn : 4 ≤ (N:ℝ)*ε^2)
    (hx : 0 ≤ ξ) (small : ξ ≤ ε^2/4)
    (inp : Input T b g c ξ) (norm : Normalized T c ξ Y W)
    (count : P = fun j => Common.productSet (Z (j+1)) (familyLen I))
    (one : ∀ j ≤ N, 1 ∈ Z j)
    (comm : ∀ j ≤ N, ∀ a ∈ Z j, ∀ b ∈ Z j, Commute a b)
    (inside : ∀ j < N, P j ⊆ Z j)
    (tr : ∀ j < N, ∀ a ∈ P j, ∀ x ∈ X j, x*a ∈ Z j)
    (nm : ∀ j < N, ∀ a ∈ P j, ∀ i, ∀ y ∈ normalizers Y W i, y*a*y⁻¹ ∈ Z j) :
    ∃ j < N, ∃ q : ↥(P j) → ℝ, IsLaw q ∧
      AverageData T b c q (fun _ => X j) (normalizers Y W) ε := by
  subst P
  obtain ⟨j,hj,q,hq,x,y⟩ :=
    Common.common T (weights I) weights_nn (vectors T b c)
      (input_finite T inp) ((input_size T inp).trans (by norm_num))
      Z (fun j _ => X j) (fun _ => normalizers Y W) he he1 hn one comm inside
      (fun j hj a ha _ => tr j hj a ha) nm (fun _ _ => packed_drift T b norm hx small)
  exact ⟨j,hj,q,hq,x,y⟩

#print axioms common_at
end ConcreteF.TriEnergy.Signed
