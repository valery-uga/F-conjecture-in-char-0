import FRPoleTable
import FROddUnion

/-!
# Quantitative pole exclusion on a finite table

One period law, shared by all the candidates at a given place, uses
two endpoint tests. Their displacement errors are summed over places.
They are not multiplied by the number of candidate poles or test shifts.
-/

open scoped Classical BigOperators
open RationalSections RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.Final.PoleData ConcreteF.Motions
noncomputable section
namespace ConcreteF.Table

variable {k V A C : Type*} [Field k] [Fintype V] [Fintype A] [CommRing A]
    (T : Table k) {w : k} {d : ℕ}
    {R B J : V → Type*} [∀ v, CommRing (R v)] [∀ v, Fintype (R v)]
    [∀ v, Fintype (J v)] [∀ v, Fintype (B v)]

def poleRay (z : Bool) (r : k) : RatFunc k :=
  RatFunc.C (endpoint k z) + RatFunc.C r * (RatFunc.X - RatFunc.C (endpoint k z))

def rayB (p : Paint) (i : T.Active) (z : Bool) (r : k) : Prop :=
  p.val (T.colors i (poleRay z r)) = 1

/-- Numerical inputs, per naming. On each listed offset at each place
the displacement is tested only at one anchor and t. The passing pole
condition then imposes exact periods for every good constant. -/
structure PoleInputs
    (u : A → k) (p : Paint) (S : V → T.Active → Prop)
    (π : ∀ v, A →+* R v) (c : ∀ v, C → R v)
    (pass : V → T.Active → C → Prop)
    (P : ∀ v, PoleData (R v) k (J v)) (ξ : V → k)
    (N : ℕ) : Prop where
  endpoints : ∃ e₀ e₁ : Bool → V → ℝ,
    (∀ z, (∑ v, e₀ z v) ≤ (1/(N:ℝ))/8) ∧
    (∀ z, (∑ v, e₁ z v) ≤ (1/(N:ℝ))/8) ∧
    (∀ z v a, mass T.wt (fun i => S v i ∧ T.rayB p i z ((P v).shift (ξ v) a)) ≤ e₀ z v) ∧
    (∀ z v a, mass T.wt (fun i => S v i ∧ ¬T.rayB p i z (1+(P v).shift (ξ v) a)) ≤ e₁ z v)
  periods : ∀ v i, S v i → ∀ z t, pass v i t → ∀ y,
    goodRatio (π v) u (T.constantAt p i) z y → ∃ j,
      (P v).step j = Ring.inverse (c v t - endpoint (R v) z) *
        (residueRatio (π v) y - (1 - endpoint (R v) z)) ∧
      (P v).passes (ξ v) (fun s => flag (T.rayB p i z s)) j

def overCap {Z : Type*} [Fintype Z] (res : C → Z) (pass : C → Prop) (N : ℕ) :=
  (N : ℝ) < ((residueSet res pass).card : ℝ)

variable [∀ v, Nontrivial (R v)]

theorem pole_exceptions (h : T.tests w d) (size : (T.expand w d).card ≤ 2*T.core.card)
    (u : A → k) (hu : Function.Injective u) (mem : ∀ a, RatFunc.C (u a) ∈ opSet w d)
    (hsmall : ∀ a b, (e : a ≠ b) → small w d (PoleData.affine (u a) (u b) (hu.ne e)))
    (p : Paint) (S : V → T.Active → Prop)
    (named : ∀ v i, S v i → T.poleNaming p i)
    (disj : ∀ i v v', S v i → S v' i → v = v')
    (π : ∀ v, A →+* R v) (surj : ∀ v, Function.Surjective (π v))
    (rare : ∀ v, nonunitRate (R v) ≤ 1/2)
    (c : ∀ v, C → R v) (res : ∀ v, C → B v) (pass : V → T.Active → C → Prop)
    (hc : ∀ v t, IsUnit (c v t) ∧ IsUnit (c v t - 1))
    (diff : ∀ v t t', res v t ≠ res v t' → IsUnit (c v t-c v t'))
    (P : ∀ v, PoleData (R v) k (J v)) (ξ : V → k)
    {N : ℕ} (n : 0 < N)
    (tests : T.PoleInputs u p S π c pass P ξ N) :
    (∑ v, mass T.wt (fun i => S v i ∧ overCap (res v) (pass v i) N)) ≤ 33/(N:ℝ) := by
  obtain ⟨e₀,e₁,s₀,s₁,h₀,h₁⟩ := tests.endpoints
  have hs := T.pole_sparse h size u hu mem hsmall p S named disj R π surj rare n le_rfl
  have unit (v : V) (t : C) (z : Bool) : IsUnit (c v t - endpoint (R v) z) := by
    cases z
    · simpa [endpoint] using (hc v t).1
    exact (hc v t).2
  have hn : 0 < 1/(N : ℝ) := by positivity
  have hstep (v : V) := residue_exceptions (P v) (ξ v) T.wt T.wt_nn (S v) (T.rayB p)
    (fun z => e₀ z v) (fun z => e₁ z v) (fun z => h₀ z v) (fun z => h₁ z v)
    (c v) (res v) (pass v) (unit v) (diff v) (residueRatio (π v))
    (fun i => goodRatio (π v) u (T.constantAt p i)) (tests.periods v) hn
  have total := Finset.sum_le_sum (s := Finset.univ) (fun v _ => hstep v)
  simp only [one_div,inv_inv] at total
  unfold overCap
  refine total.trans ?_
  simp only [Finset.sum_add_distrib,← Finset.mul_sum]
  simp only [one_div] at hs
  have hfinal := add_le_add (add_le_add hs
    (mul_le_mul_of_nonneg_left (add_le_add (s₀ false) (s₁ false)) (by norm_num : (0:ℝ) ≤ 2)))
    (mul_le_mul_of_nonneg_left (add_le_add (s₀ true) (s₁ true)) (by norm_num : (0:ℝ) ≤ 2))
  exact hfinal.trans_eq (by ring)

/-- The complement of the exceptional event has a cap depending on the
row, simultaneously valid for all candidates, including all triples. -/
theorem cap_exists {Z : Type*} [Fintype Z] {res : C → Z} {pass : C → Prop} {N : ℕ}
    (h : ¬overCap res pass N) :
    ∃ S : Finset Z, (S.card : ℝ) ≤ N ∧ ∀ t, pass t → res t ∈ S :=
  ⟨residueSet res pass,not_lt.mp h,fun t ht => residueSet_mem.mpr ⟨t,ht,rfl⟩⟩

#print axioms pole_exceptions
#print axioms cap_exists
end ConcreteF.Table
