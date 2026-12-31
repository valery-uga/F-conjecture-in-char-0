import CommonDraw
import NetBound

/-!
# From transport estimates to a contradiction

Both sides use exactly the same product of finite sets of retained matrices.
In particular, averaging cannot change the choices of the loss estimates,
the tested pole lists or the assigned parts of the original and child charts.
-/
open scoped Classical BigOperators
open RationalSections RationalSections.Rooted
noncomputable section
namespace ConcreteF.Final

variable {I V O k J : Type*} [Fintype I] [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype J] [CommRing O] [Field k]
    {R Z : V → Type*} [∀ v, CommRing (R v)] [∀ v, Fintype (R v)]
    [∀ v, Nontrivial (R v)] [∀ v, CommRing (Z v)] [∀ v, Nontrivial (Z v)]
    {G : QuotientLift O k (∀ v, R v)} {L : ∀ v, QuotientLift O k (R v)}
    {w : k} {d : ℕ} {S : Finset (RatFunc k)}
    {wt : I → ℝ} {χ : I → RatFunc k → Fin 4} {e : V → ℝ}
    {A E : V → I → Prop} {z : O}

def drawOdd (G : QuotientLift O k (∀ v, R v)) (L : ∀ v, QuotientLift O k (R v))
    (z : O) (χ : I → RatFunc k → Fin 4)
    (a : JointDraw (fun v => (L v).red z)) (i : I) : Prop :=
  Blocks.parity (χ i ∘ marksOf G L z a)

set_option exponentiation.threshold 2048
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

/-- The main finite quotient contradiction, with the earlier analytic inputs
still visible. Capping the number of residues pointwise is enough to use
the pole lemma, irrespective of overlaps with the first family of weights. -/
theorem no_transport
    (j : Joint G L w d S wt χ (fun v => cut wt (A v)) e)
    (hz : (G.emb z)^3 = 1) (ne : G.emb z ≠ 1)
    (ez : RatFunc.C (G.emb z) ∈ opSet w d)
    (mov : ∀ v, (L v).FractionMovement w (d+5) (cut wt (A v)) χ (e v))
    (se : ∑ v, e v ≤ 1/2^900) (hr : ∀ v, nonunitRate (R v) ≤ 1/2^816)
    (π : ∀ v, R v →+* Z v)
    (pass : V → TripleIndex → I → JointDraw (fun v => (L v).red z) → Prop)
    {exc : V → I → Prop}
    (control : PoleControl Z (fun v => cut wt (E v)) pass (globalPoleTest G L z π) exc)
    (s : Stages wt E J)
    (piece : JointDraw (fun v => (L v).red z) → TripleIndex → I → Prop)
    (assigned : ∀ a, Candidates wt (drawOdd G L z χ a) (piece a))
    (travel : ∀ a t, Transports s A (fun v i => pass v t i a) (piece a t)) :
    False := by
  have cap (v : V) (i : I) (pi : 0 < cut wt (E v) i) (ok : ¬exc v i) :
      ∃ T : Finset (Z v), (T.card : ℝ) ≤ 2^24 ∧
        ∀ t a, pass v t i a →
          (L v).firstResidue (π v) (globalPole G z t (fun u => (a u).val)) ∈ T := by
    obtain ⟨T,hT,h⟩ := control.cap v i pi ok
    refine ⟨T,hT,fun t a hit => ?_⟩
    obtain ⟨b,hb,eb⟩ := h t a hit
    exact (show (L v).firstResidue (π v)
      (globalPole G z t (fun u => (a u).val)) = b from eb).symm ▸ hb
  obtain ⟨a,four,small⟩ := j.common_miss hz ne ez mov se hr π _
    exc pass control.nn control.total control.exc cap
  have cover := coverage_for_draws j.nonneg (drawOdd G L z χ) pass piece assigned travel a
  change mass wt (drawOdd G L z χ a) = 4 at four
  change mass wt (drawOdd G L z χ a) ≤
    1 + oddScore G L z (fun v => cut wt (A v)) χ a + poleScore (fun v => cut wt (E v)) pass a at cover
  linarith only [cover, four, small]

#print axioms no_transport
end ConcreteF.Final
