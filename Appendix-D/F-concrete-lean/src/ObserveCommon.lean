import ObserveGap

/-! Minimize the whole tuple of color indicators at a chart, using one
law for every coordinate. -/
open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 850000
variable {k I J : Type*} [Field k] [Fintype I] [Fintype J] {T : Table k}
    {e : ℝ} {N : ℕ}

theorem joint (g : J → Posn k) (f : J → I → T.Point → ℝ)
    (hf : ∀ j i, FiniteVec T (f j i))
    (S : ℕ → J → Finset (RatFunc k))
    (zero : ∀ n j, 0 ∈ S n j) (inc : ∀ n < N, ∀ j, S n j ⊆ S (n+1) j)
    (hn : 0 < N) (size : ∑ j, familySq T (fun _ => 1) (f j) ≤ N*e^2) :
    ∃ n < N, ∃ p : ∀ j, Projection T (g j) (f j) (S n j), ∃ r : J → ℝ,
      (∀ j, 0 ≤ r j) ∧ ∑ j, r j ^ 2 ≤ e^2 ∧
      ∀ j a, (∀ b ∈ S n j, a+b ∈ S (n+1) j) → ∀ i,
        rootNorm T (shift T (translateAt (g j) a) ((p j).out i) - (p j).out i) ≤ 2*r j := by
  let p := fun n j => Classical.choice (projection (g j) (hf j) (zero n j))
  let cost := fun n => ∑ j, (p n j).value
  have start : cost 0 ≤ N*e^2 :=
    (Finset.sum_le_sum fun j _ => (p 0 j).le (hf j)).trans size
  have last : 0 ≤ cost N :=
    Finset.sum_nonneg fun j _ => familySq_nonneg T _ (fun _ => zero_le_one) (p N j).out
  obtain ⟨n,lt,h⟩ := decreasing_step cost hn last start
  refine ⟨n,lt,p n,fun j => Real.sqrt ((p n j).value-(p (n+1) j).value),
    fun _ => Real.sqrt_nonneg _,?_,fun j a ha i =>
      (p n j).drift (p (n+1) j) (hf j) (inc n lt j) a ha i⟩
  have eq (j) := Real.sq_sqrt ((p n j).gap (p (n+1) j) (inc n lt j))
  simp only [eq,Finset.sum_sub_distrib]
  exact sub_le_iff_le_add'.mpr h

#print axioms joint
end ConcreteF.Windows.Observe
