import SpectralPoint
import SpectralRequests
import VecTreeTwo

/-!
# From two matched experiments to the signed place vectors

The input tests are precisely the two finite comparisons of the horizontal
triangle and the selected amplitude movements. The result gives the signed
decomposition and both the individual and cutwise motion estimates.
-/

open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.TriEnergy.Tree ConcreteF.TriEnergy.Signed
noncomputable section
namespace ConcreteF.TriEnergy.Spectral

variable {k S J A : Type*} [Field k] [Fintype S] [Fintype A]
    {T : Table k} {o : Offer kˣ J} {t δ : ℝ}
    {q : S → A → ℝ} {x : S → A → kˣ}
    {z : k} {d e M N : ℕ} {sign r : S → kˣ}

theorem pair_from_experiments (v₀ : S) (test : T.tests z d)
    (bd : T.Boundary z d) (ex : d*(T.expand z d).card ≤ (d+1)*T.core.card)
    (hd : 0 < d) (sm : 1/(d:ℝ) ≤ t) (lim : e+3 ≤ d)
    (ht : 0 < t) (small : t ≤ 1/1024)
    (n : 0 < N) (bound : 4*(Fintype.card S:ℝ) ≤ (N:ℝ)*t)
    (pq : ∀ v, IsLaw (q v)) (a : PairMinima T o t)
    (hδ : 0 ≤ δ) (ok : offsetDrift T a.b q x sign r M N δ)
    (total : (Fintype.card S:ℝ) * δ ≤ 3*t)
    (same : PairExperiment T o (Common (z := z) (e := e) (t := t) o q x sign r M N))
    (independent : PairExperiment T o (Separate (z := z) (e := e) (t := t) o q x sign r M N))
    (Y : Cut S → Finset kˣ) (φ : S → kˣ → kˣ)
    (inc : requested Y φ ⊆ o.tests) {Γ : S → Finset kˣ}
    (need : ∀ v, liftNeeded Y φ v ⊆ Γ v)
    (port : Port T a.b q x Γ t)
    (i : Fin 2) :
    let D := pairAction k i
    let c := pieces T D q x v₀ (a.b i)
    PairOutput T (a.b i) c t ∧ PairMotion T c t (fun C => (Y C).image D) ∧
      ∀ v p, |c v p| ≤ 1 := by
  have gap := operator_gap test bd ex hd sm lim ht small n bound pq a
    hδ ok total same independent
  obtain ⟨b0,b1,_⟩ := horizontal_outputs test ht.le a i
  exact ⟨minima_pair_output T pq x v₀ test ht.le a gap i,
    minima_pair_motion pq v₀ a ht.le Y φ inc need port i,
    fun v p => B_pointwise T (pairAction k i) pq x v₀ v b0 b1 p⟩

/-- The union over a selected product of amplitude shifts is covered by a
single bounded expansion independent of the coefficients of the averages. -/
theorem pair_support (v₀ : S) (a : PairMinima T o t) (q : S → A → ℝ)
    (x : S → A → kˣ)
    (center : ∀ u ∈ o.center, RatFunc.C (u:k) ∈ opSet z e)
    (amplitudes : ∀ j l, RatFunc.C (x j l:k) ∈ opSet z e)
    (he : 1 ≤ e) (i : Fin 2) (v : S) :
    Supported T z (e+3+Fintype.card S*(3*(e+3)+16))
      (pieces T (pairAction k i) q x v₀ (a.b i) v) := by
  have hm : RatFunc.C (pairM k i) ∈ opSet z e := by
    fin_cases i
    · simp [pairM,opSet_zero]
    change RatFunc.C (-1:k) ∈ opSet z e
    rw [map_neg,map_one]
    exact opSet_mono _ he (opSet_neg (opSet_one _ 0))
  have hc : RatFunc.C (pairC k i) ∈ opSet z e := by
    fin_cases i <;> simp [pairC,opSet_zero,opSet_one]
  exact B_supported T (pairAction k i) x q v₀ v
    (fun j l => rowOp_small hm hc (amplitudes j l)) (a.indicator_support i hm hc center)

#print axioms pair_from_experiments
#print axioms pair_support

end ConcreteF.TriEnergy.Spectral
