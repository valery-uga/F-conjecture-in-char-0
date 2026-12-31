import LocalEightSamples
import FRAggregate

/-!
# Uniform bound on the regular part after reduction

All event and sampling inequalities are consequences of the ArrayLaw
on S and a sum of single-observation errors over the places. The finite
test list size and the number of places do not multiply our bound.
-/
open scoped Classical BigOperators
open RationalSections.Rooted
noncomputable section
namespace ConcreteF.Final

variable {I V O k A : Type*} [Fintype I] [Fintype V] [CommRing O] [Field k] [Fintype A]
    {R : V → Type*} [∀ v, CommRing (R v)] [∀ v, Fintype (R v)] [∀ v, Nontrivial (R v)]
    {G : QuotientLift O k (∀ v, R v)} {L : ∀ v, QuotientLift O k (R v)}
    {w : k} {d : ℕ} {S : Finset (RatFunc k)}
    {wt : I → ℝ} {W : V → I → ℝ} {χ : I → RatFunc k → Fin 4} {e : V → ℝ}

set_option exponentiation.threshold 2048
set_option maxRecDepth 4096

theorem Joint.regular (j : Joint G L w d S wt χ W e)
    (se : ∑ v, e v ≤ 1/2^900) (hr : ∀ v, nonunitRate (R v) ≤ 1/2^816)
    (X : ∀ v, A → Hesse → Pt (R v)) (law : ∀ v, DrawLaw (X v)) :
    (𝔼 a, ∑ v, mass (W v) (fun i => oddGood ((L v).colors (χ i)) (X v a))) ≤ 42/100 := by
  obtain ⟨T3,Tn,Tl,h3,hn,hl,s3,sn,sl,ht⟩ := j.sample_bounds se
  exact odd_aggregate X law W j.pieces (fun v i => (L v).colors (χ i)) T3 Tn Tl e
    hr h3 hn hl j.err_nn s3 sn sl se ht

#print axioms Joint.regular
end ConcreteF.Final
