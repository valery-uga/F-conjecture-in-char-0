import VecTreeTarget
import VecMask

/-!
# Operator comparison for the two horizontal experiments

Take the same probability law on amplitudes in both experiments.
Triple ties cost at most t/4 and failures of one of the three marginal
couplings cost at most 3t. The mask formulas apply with no conditioning
of the amplitudes on successful coupling.
-/
open scoped Classical BigOperators
open ConcreteF.Final
open ConcreteF.TriEnergy.Spectral
noncomputable section
namespace ConcreteF.TriEnergy.Tree

variable {S A B k J : Type*} [Fintype S] [Fintype A] [Fintype B] [Field k]
    {N M e d : ℕ} {q : S → A → ℝ} {x : S → A → kˣ} {p : B → ℝ}
    {sign r : S → kˣ} {z : k} {t δ : ℝ} {T : Table k} {o : Offer kˣ J}

abbrev Pairs (o : Offer kˣ J) (p : B → ℝ) (rank : S → B → Fin (3*N))
    (q : S → A → ℝ) (x : S → A → kˣ) (sign r : S → kˣ) (M : ℕ)
    (ξ : ScalarLaw z e t) :=
  Matched o (targetLaw p q) (fun a b c => separated rank a.1 b.1 c.1)
    (lead rank x sign r M) ξ

abbrev Common (o : Offer kˣ J) (q : S → A → ℝ) (x : S → A → kˣ)
    (sign r : S → kˣ) (M N : ℕ) (ξ : ScalarLaw z e t) :=
  Pairs o (commonLevels N) (fun _ i => i) q x sign r M ξ

abbrev Separate (o : Offer kˣ J) (q : S → A → ℝ) (x : S → A → kˣ)
    (sign r : S → kˣ) (M N : ℕ) (ξ : ScalarLaw z e t) :=
  Pairs o (separateLevels S N) (fun v i => i v) q x sign r M ξ

theorem replacement (test : T.tests z d) (ht : 0 < t) (a : PairMinima T o t)
    (pq : ∀ v, IsLaw (q v)) {rank : S → B → Fin (3*N)}
    (tie : av p p p (fun i j l => flag (¬separated rank i j l)) ≤ t/4)
    {ξ : ScalarLaw z e t} (paired : Pairs o p rank q x sign r M ξ)
    {C : ℝ}
    (ready : |targetMean T a.b (targetLaw p q) (lead rank x sign r M) - C| ≤
      Fintype.card S * δ) (total : (Fintype.card S:ℝ) * δ ≤ 3*t) :
    |pairTest T ξ a.b - C| ≤ 12*t := by
  have c := pair_match test ht a _
    ((target_tie (p := p) rank pq).trans_le tie) (lead rank x sign r M) paired
  rw [abs_le] at c ready ⊢
  constructor <;> linarith only [c.1,c.2,ready.1,ready.2,total]

theorem couple_common (test : T.tests z d) (ht : 0 < t)
    (n : 0 < N) (bound : 4*(Fintype.card S:ℝ) ≤ (N:ℝ)*t)
    (pq : ∀ v, IsLaw (q v)) (a : PairMinima T o t)
    (hd : 0 ≤ δ) (ok : offsetDrift T a.b q x sign r M N δ)
    (total : (Fintype.card S:ℝ) * δ ≤ 3*t)
    (ξ : ScalarLaw z e t) (matched : Common o q x sign r M N ξ) :
    |pairTest T ξ a.b - commonForm T a.b q x| ≤ 12*t := by
  have hf := a.b_finite (fun _ => finiteVec_indicator T (baseEvent T))
  have size (i : Fin 2) := (horizontal_outputs test ht.le a i).2.2.1
  exact replacement (rank := fun (_ : S) i => i) test ht a pq
    (ties_common S n bound) matched (common_cost n pq hf size hd ok) total

theorem tie_sep {t : ℝ} (S : Type*) [Fintype S] (n : 0 < N)
    (bound : 4*(Fintype.card S:ℝ) ≤ (N:ℝ)*t) :
    av (separateLevels S N) (separateLevels S N) (separateLevels S N)
      (fun x y z => flag (¬ separated (fun v (a : S → Fin (3*N)) => a v) x y z)) ≤ t/4 := by
  unfold separated
  exact ties_independent S n bound

set_option maxHeartbeats 450000 in
theorem couple_independent (test : T.tests z d) (ht : 0 < t)
    (n : 0 < N) (bound : 4*(Fintype.card S:ℝ) ≤ (N:ℝ)*t)
    (pq : ∀ v, IsLaw (q v)) (a : PairMinima T o t)
    (hd : 0 ≤ δ) (ok : offsetDrift T a.b q x sign r M N δ)
    (total : (Fintype.card S:ℝ) * δ ≤ 3*t)
    (ξ : ScalarLaw z e t) (matched : Separate o q x sign r M N ξ) :
    |pairTest T ξ a.b - separateForm T a.b q x| ≤ 12*t := by
  have hf := a.b_finite (fun _ => finiteVec_indicator T (baseEvent T))
  have size (i : Fin 2) := (horizontal_outputs test ht.le a i).2.2.1
  exact replacement (S := S) (N := N) (M := M) (B := S → Fin (3*N))
    (p := separateLevels S N) (q := q) (sign := sign) (r := r) (x := x) (ξ := ξ)
    (rank := fun v (a : S → Fin (3*N)) => a v) test ht a pq
    (tie_sep S n bound) matched (separate_cost n pq hf size hd ok) total

/-- Equation (7) of Note F from the two single-draw experiments and
the movements at the chosen amplitude level. -/
theorem operator_gap (test : T.tests z d)
    (bd : T.Boundary z d) (ex : d*(T.expand z d).card ≤ (d+1)*T.core.card)
    (hd : 0 < d) (sm : 1/(d:ℝ) ≤ t) (lim : e+3 ≤ d)
    (ht : 0 < t) (small : t ≤ 1/1024)
    (n : 0 < N) (bound : 4*(Fintype.card S:ℝ) ≤ (N:ℝ)*t)
    (pq : ∀ v, IsLaw (q v)) (a : PairMinima T o t)
    (hδ : 0 ≤ δ) (ok : offsetDrift T a.b q x sign r M N δ)
    (total : (Fintype.card S:ℝ) * δ ≤ 3*t)
    (same : PairExperiment T o (Common (z := z) (e := e) (t := t) o q x sign r M N))
    (independent : PairExperiment T o (Separate (z := z) (e := e) (t := t) o q x sign r M N)) :
    |commonForm T a.b q x - separateForm T a.b q x| ≤ 158*t :=
  horizontal_gap test bd ex hd sm lim ht small a same independent
    (couple_common test ht n bound pq a hδ ok total)
    (couple_independent test ht n bound pq a hδ ok total)

#print axioms couple_common
#print axioms couple_independent
#print axioms operator_gap
end ConcreteF.TriEnergy.Tree
