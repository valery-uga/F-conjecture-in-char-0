import VecTreeLaw
import VecTreeCorrelation

/-!
# From a one-draw coupling to the leading-ratio experiment

The relation good compares one sampled field element to its target at
the listed places. The ratio condition asks only that the auxiliary
multiplier actually belongs to the finite tests of the selected node.
Geometric coupling errors and tied levels are both paid in the proof.
-/

open scoped Classical BigOperators
open ConcreteF.Final
noncomputable section
namespace ConcreteF.TriEnergy.Tree

variable {k J A : Type*} [Field k] [Fintype A]
    {T : Table k} {o : Offer kˣ J} {z : k} {e d : ℕ} {t : ℝ}

def Matched (o : Offer kˣ J) (p : A → ℝ)
    (clean : A → A → A → Prop) (ratio : A → A → A → kˣ)
    (q : ScalarLaw z e t) : Prop :=
  ∃ good : ↥q.support → A → Prop, Nonempty (Coupling q.p p good t) ∧
  ∀ a b c x y u, good a x → good b y → good c u → clean x y u →
    c.val - a.val ≠ 0 ∧ ∃ r ∈ o.tests,
      b.val - a.val = (c.val - a.val) * ((ratio x y u * r : kˣ) : k)

abbrev pairAction (k : Type*) [Field k] := action (pairM k) (pairC k)

def targetMean (T : Table k) (b : Vectors T (Fin 2))
    (p : A → ℝ) (ratio : A → A → A → kˣ) : ℝ :=
  av p p p (fun x y u => corr T (pairAction k) pairWeight b (ratio x y u))

theorem pair_match (test : T.tests z d) (ht : 0 < t) (a : PairMinima T o t)
    {p : A → ℝ} (clean : A → A → A → Prop)
    (tie : av p p p (fun x y u => flag (¬clean x y u)) ≤ t/4)
    (ratio : A → A → A → kˣ)
    {q : ScalarLaw z e t} (h : Matched o p clean ratio q) :
    |pairTest T q a.b - targetMean T a.b p ratio| ≤ 9*t := by
  obtain ⟨good,⟨C⟩,law⟩ := h
  have finite := a.b_finite (fun _ => finiteVec_indicator T (baseEvent T))
  have size : familySq T pairWeight a.b ≤ 1 :=
    (a.norm_sq pairWeight_law.nn).trans_eq
      ((indicator_norm T pairWeight_law _).trans (baseEvent_mass T test))
  rw [pairTest_triple q finite]
  apply C.estimate ht.le clean tie
  · exact fun _ _ _ => cross_abs pairWeight_law.nn finite size _ _ _ _
  · exact fun _ _ _ => corr_abs _ pairWeight_law.nn finite size _
  intro r s u x y v gr gs gu same
  obtain ⟨nu,j,hj,eq⟩ := law _ _ _ _ _ _ gr gs gu same
  rw [cross_ratio T (pairM k) (pairC k) pairWeight a.b nu eq]
  exact (corr_diff (pairAction k) pairWeight_law.nn finite size (ratio x y v) j).trans
    (a.drift pairWeight_law.nn (fun _ => finiteVec_indicator T (baseEvent T)) ht.le j hj)

#print axioms pair_match
end ConcreteF.TriEnergy.Tree
