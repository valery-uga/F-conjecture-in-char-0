import ObserveTest

/-! A word of motion along one direction is one scalar shift. -/
open scoped Classical
open RatFunc (C X)
open RationalSections.LabelHeight (sub)
open ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy
open Multiplicative
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 800000
variable {k I A : Type*} [Field k] [Fintype I] {n : ℕ}
variable [Fintype A] {T : Table k} {e d : ℝ}

theorem empirical {J : I → Type*} [∀ i, Fintype (J i)] {m : A → ℝ}
    (hm : IsLaw m) (small : ∀ a, m a ≤ d) (hd : 0 ≤ d)
    (he : 0 ≤ e) (one : e ≤ 1) {r : I → ℝ} (rn : ∀ i, 0 ≤ r i)
    (err : ∑ i, r i ^ 2 ≤ e^2)
    (q : ∀ i, J i → ℝ) (hq : ∀ i, IsLaw (q i)) (w : ∀ i, J i → RatFunc k)
    (g : I → Posn k) (x : I → RatFunc k) (c : I → Fin 4) (z : I → A → RatFunc k)
    (f : I → T.Point → ℝ) (hf : ∀ i, FiniteVec T (f i))
    (norm : ∑ i, sqNorm T (f i) ≤ 1)
    (ds : ∀ i a, rootNorm T (shift T (translateAt (g i) (w i a)) (f i) - f i) ≤ r i)
    (dg : ∀ i a, rootNorm T (shift T (translateAt (g i) (z i a)) (f i) - f i) ≤ r i) :
    let X := fun i => bit T (g i (x i)) (c i)
    let ξ := fun i => f i * X i
    let S := fun i a => translateAt (g i) (w i a)
    let U := fun a i => translateAt (g i) (z i a)
    let Y := fun i => avgShift T (q i) (S i) (ξ i)
    (∀ i a, rootNorm T (shift T (S i a) (Y i) - Y i) ≤ 2*r i) →
    (∀ i a, rootNorm T (shift T (U a i) (Y i) - Y i) ≤ 2*r i) →
    (∀ i a b, a ≠ b → ∃ N K, Nonempty (Test T (f i) (Y i) (g i) (x i)
      (z i b-z i a) (w i) e (r i) N K)) →
    familyNorm T (fun _ => 1) ((fun i => f i * avgShift T m (fun a => U a i) (X i)) -
      (fun i => f i * avgShift T (q i) (S i) (X i))) ≤ Real.sqrt d + 7 * Real.sqrt e := by
  intro X ξ S U Y ys yu test
  have hx (i u) : |X i u| ≤ 1 := by
    unfold X bit
    rw [abs_of_nonneg (flag_nn _)]
    exact flag_le _
  have size : ∑ i, sqNorm T (ξ i) ≤ 1 := by
    refine (Finset.sum_le_sum fun i _ => ?_).trans norm
    rw [←rootNorm_sq,←rootNorm_sq]
    exact pow_le_pow_left₀ (rootNorm_nn _ _) (rootNorm_mul_bound T (hf i) (hx i)) _
  refine sample hm small hd he one err q hq S U f X hf norm hx ds dg ys yu ?_
  intro a b ne
  refine correlation he err size (U a) (U b) (Y:=Y) ?_
  intro i
  obtain ⟨N,K,⟨t⟩⟩ := test i a b ne
  unfold U
  rw [translate_diff]
  exact t.bound (hq i) (hf i) he (rn i) (c i) rfl (ys i)

#print axioms empirical
end ConcreteF.Windows.Observe
