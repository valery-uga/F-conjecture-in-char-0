import SignedCutAdaptive
import SpectralPair

/-!
# From the paired local experiments to one-place witnesses

The input to this implication is a horizontal node with the two finite
scalar-law experiments and their amplitude shifts, an exclusion of
translation-invariant vectors, and a witness for small translations
simultaneously at the ambient places. The proof produces the singleton
witnesses on the same table, for the prescribed translation and dilation
lists. No signed decomposition or conclusion about cut comparisons is
assumed.
-/

open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.Motions ExplicitCurve
open RationalSections.Localization (PrimeOf AllPlaces placeNorm)
noncomputable section
namespace ConcreteF.TriEnergy.Signed
open ConcreteF.TriEnergy.Tree ConcreteF.TriEnergy.Spectral

variable {k : Type*} [Field k] {A : Type*} [Fintype A]
theorem avg_bound (T : Table k) {p : A → ℝ} (hp : IsLaw p)
    (s : A → Posn k) {f : T.Point → ℝ} (bound : ∀ x, |f x| ≤ 1) (z : T.Point) :
    |avgShift T p s f z| ≤ 1 := by
  change |wgt p (fun i => f (T.act (s i)⁻¹ z))| ≤ 1
  apply abs_le.mpr
  refine ⟨?_,hp.le (fun i => (abs_le.mp (bound _)).2)⟩
  rw [← hp.const (-1)]
  exact wgt_mono hp.nn (fun _ => (abs_le.mp (bound _)).1)

def queries (S : Places) (t : ℝ) (d : ℕ) (C : Cut ↥S) :=
  allMul (restrictPlaces C) t d

variable {J : Type*} {S : Places} {T : Table Ground} {o : Offer Groundˣ J}
  {q : ↥S → A → ℝ} {x : ↥S → A → Groundˣ} {sign r : ↥S → Groundˣ}
  {t u τ δ η₀ η win : ℝ} {e d M N budget : ℕ}
  {L : Layers} {h : ℕ → ℕ} {g : T.Point → ℝ} {F : T.Active → Prop}

set_option maxHeartbeats 900000 in
theorem experiments_to_places (v₀ : ↥S) (test : T.tests omegaK d)
    (bd : T.Boundary omegaK d) (ex : d*(T.expand omegaK d).card ≤ (d+1)*T.core.card)
    (hd0 : 0 < d) (sm : 1/(d:ℝ) ≤ t) (lim : e+3 ≤ d)
    (ht0 : 0 < t) (small : t ≤ 1/1024)
    (n : 0 < N) (bound : 4*(Fintype.card ↥S:ℝ) ≤ (N:ℝ)*t)
    (pq : ∀ v, IsLaw (q v)) (a : PairMinima T o t)
    (hu : 0 ≤ u) (ok : offsetDrift T a.b q x sign r M N u)
    (total : (Fintype.card ↥S:ℝ) * u ≤ 3*t)
    (same : PairExperiment T o (Tree.Common (z := omegaK) (e := e) (t := t) o q x sign r M N))
    (independent : PairExperiment T o (Separate (z := omegaK) (e := e) (t := t) o q x sign r M N))
    (φ : ↥S → Groundˣ → Groundˣ)
    (inc : requested (queries S win (selectionDepth budget)) φ ⊆ o.tests)
    {Γ : ↥S → Finset Groundˣ}
    (need : ∀ v, liftNeeded (queries S win (selectionDepth budget)) φ v ⊆ Γ v)
    (port : Port T a.b q x Γ t)
    (ad : Adequate L S budget win (workError τ δ η₀ η))
    (length : jump h (stages (workError τ δ η₀ η)) ≤ L.steps)
    (price : ∀ j < stages (workError τ δ η₀ η), primeP ≤ h j ∧ h j ≤ budget)
    (ht : 0 < τ) (ht1 : τ ≤ 1) (hd : 0 < δ) (hd1 : δ ≤ 1) (he : 0 < η₀) (hη : 0 < η)
    {Z : Finset Ground} (hz : ∀ z ∈ Z, RatFunc.C z ∈ opSet omegaK budget)
    (hn : Tree.levels (cutError τ δ η₀/2) ≤ budget)
    (exc : TranslationExclusion T F (Z.image moveConst)
      ((δ/10^6/4)*(separationLevel (level τ δ) (δ/10^6))^2) η₀)
    (fg : FiniteVec T g) (ng : 0 ≤ g) (bg : rootNorm T g ≤ 1)
    (dg : Moves T g (L.support moveConst 0) (2*workError τ δ η₀ η))
    (pr : t ≤ (workPrecision τ δ η₀ η)^2/4096) (i : Fin 2) :
    let D := pairAction Ground i
    ∃ j < stages (workError τ δ η₀ η), ∃ y : ↥S → T.Point → ℝ,
      Result T F (a.b i) g y
        (targets moveConst D S win (h j) (4*(2*L.denom (jump h j)))) τ (level τ δ) δ η ∧
      ∀ v p, y v p ≤ 1 := by
  obtain ⟨side,motion,pt⟩ := pair_from_experiments v₀ test bd ex hd0 sm lim ht0 small n bound
    pq a hu ok total same independent _ φ inc need port i
  have scale : Scales moveConst (pairAction Ground i) :=
    row_motion (pairM _ i) (pairC _ i)
  let c := pieces T (pairAction Ground i) q x v₀ (a.b i)
  have motion' : PairMotion T c t (allGroups (pairAction Ground i) S win (selectionDepth budget)) :=
    motion
  obtain ⟨j,hj,p,hp,done⟩ := external ad scale length price ht ht1 hd hd1 he hη hz hn
    exc fg ng bg dg ht0.le pr side motion'
  exact ⟨j,hj,_,done,fun v z => avg_bound T hp Subtype.val (pt v) z⟩

#print axioms experiments_to_places
end ConcreteF.TriEnergy.Signed
