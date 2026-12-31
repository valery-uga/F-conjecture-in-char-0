import FRPoleEnd

/-!
# Simultaneous bound over all six namings

The selected regular pieces need only be disjoint subweights of the core
with the appropriate active triangle. No stationary property of these
subweights appears in the argument.
-/

open scoped Classical BigOperators
open RationalSections RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.Final.PoleData ConcreteF.Motions
noncomputable section
namespace ConcreteF.Table

variable {k V A C : Type*} [Field k] [Fintype V] [Fintype A] [CommRing A]
    (T : Table k) {w : k} {d : ℕ}
    {R B J : V → Type*} [∀ v, CommRing (R v)] [∀ v, Fintype (R v)]
    [∀ v, Fintype (J v)] [∀ v, Fintype (B v)] [∀ v, Nontrivial (R v)]

def namedPositive (W : V → T.Active → ℝ) (p : Paint) (v : V) (i : T.Active) :=
  0 < W v i ∧ T.poleNaming p i

/-- One pole cap is valid for every draw, outside total mass at most
six times the single-naming exception. -/
theorem all_pole_exceptions (h : T.tests w d) (size : (T.expand w d).card ≤ 2*T.core.card)
    (u : A → k) (hu : Function.Injective u) (mem : ∀ a, RatFunc.C (u a) ∈ opSet w d)
    (hsmall : ∀ a b, (e : a ≠ b) → small w d (PoleData.affine (u a) (u b) (hu.ne e)))
    (W : V → T.Active → ℝ) (under : ∀ v i, W v i ≤ T.wt i)
    (active : ∀ v i, 0 < W v i → ∃ p, T.poleNaming p i)
    (disj : ∀ i v v', 0 < W v i → 0 < W v' i → v = v')
    (π : ∀ v, A →+* R v) (surj : ∀ v, Function.Surjective (π v))
    (rare : ∀ v, nonunitRate (R v) ≤ 1/2)
    (c : ∀ v, C → R v) (res : ∀ v, C → B v) (pass : V → T.Active → C → Prop)
    (hc : ∀ v t, IsUnit (c v t) ∧ IsUnit (c v t - 1))
    (diff : ∀ v t t', res v t ≠ res v t' → IsUnit (c v t-c v t'))
    (P : ∀ v, PoleData (R v) k (J v)) (ξ : V → k)
    {N : ℕ} (n : 0 < N)
    (tests : ∀ p, T.PoleInputs u p (T.namedPositive W p) π c pass P ξ N) :
    (∑ v, mass (W v) (fun i => overCap (res v) (pass v i) N)) ≤ 198/(N:ℝ) := by
  let exc v i := overCap (res v) (pass v i) N
  let fail (p : Paint) (v : V) i := T.namedPositive W p v i ∧ exc v i
  have bound (p : Paint) : (∑ v, mass T.wt (fail p v)) ≤ 33/(N:ℝ) :=
    T.pole_exceptions h size u hu mem hsmall p (T.namedPositive W p)
      (fun _ _ g => g.2) (fun i v j a b => disj i v j a.1 b.1)
      π surj rare c res pass hc diff P ξ n (tests p)
  have each (v : V) : mass (W v) (exc v) ≤ ∑ p : Paint, mass T.wt (fail p v) := by
    let F (i : T.Active) := 0 < W v i ∧ exc v i
    refine le_trans ?_ (Odd.finite_union T.wt T.wt_nn F (fun p => fail p v) ?_)
    · unfold mass
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi : 0 < W v i
      · simp only [F,hi,true_and]
        exact mul_le_mul_of_nonneg_right (under _ _) (flag_nn _)
      rw [flag_false (show ¬F i from fun a => hi a.1),mul_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hi) (flag_nn _)
    rintro i ⟨hi,he⟩
    obtain ⟨p,hp⟩ := active _ _ hi
    exact ⟨p,⟨hi,hp⟩,he⟩
  refine (Finset.sum_le_sum (s := Finset.univ) (fun v _ => each v)).trans ?_
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (fun p _ => bound p)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (show (Fintype.card Paint : ℝ) ≤ 6 by
    exact_mod_cast Blocks.paint_card_le) (by positivity : 0 ≤ 33/(N:ℝ))).trans_eq (by ring)

#print axioms all_pole_exceptions
end ConcreteF.Table
