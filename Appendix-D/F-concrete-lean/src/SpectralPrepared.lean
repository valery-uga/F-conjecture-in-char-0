import SpectralExperiment

/-!
# Preparation of the two rank experiments

The extra requirement on a scalar law is now a one-sample coupling.
Distance between levels, relative errors in all signed products, and
legality of the ratio tests have been proved for these explicit words.
-/
open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.TriEnergy.Tree ConcreteF.TriEnergy.Signed ConcreteF.CRT
open RationalSections.Localization (PrimeOf AllPlaces placeNorm)
noncomputable section
namespace ConcreteF.TriEnergy.Spectral

variable {J U B : Type*} [Fintype U] [Fintype B]
    {T : Table Ground} {o : Offer Groundˣ J}
    {S : Places} {t : ℝ} {e d h N n j M m : ℕ} {L : ℕ → ℕ}

private theorem match_cast {X : Type*} {I I' : Fintype X} {μ : X → ℝ}
    {p : X → X → X → Prop} {b : X → X → X → Groundˣ}
    {ξ : ScalarLaw omegaK e t}
    (h : @Matched Ground J X _ I omegaK e t o μ p b ξ) :
    @Matched Ground J X _ I' omegaK e t o μ p b ξ := by
  have eq : I = I' := Subsingleton.elim _ _
  rw [← eq]
  exact h

theorem experiment_mono {A B : ScalarLaw omegaK e t → Prop}
    (ex : PairExperiment T o A) (h : ∀ a, A a → B a) : PairExperiment T o B := by
  intro f hf norm σ hσ s tests
  obtain ⟨a,E⟩ := ex f hf norm σ hσ s tests
  exact ⟨⟨a.val,h a.val a.property⟩,E⟩

variable [Nonempty ↥S]
def plan (S : Places) [Nonempty ↥S] (U : Type*) [Fintype U] (d n : ℕ)
    {t : ℝ} (ht : 0 < t) : Lengths (↥S) t :=
  Lengths.make _ ht (radiusCost U (scalarBound (d+1))) n

theorem plan_eq (S : Places) [Nonempty ↥S] (U : Type*) [Fintype U]
    (d n : ℕ) {t : ℝ} (ht : 0 < t) (j : ℕ) :
    let p := plan S U d n ht
    p.radial j =
      n + 2 * (radiusCost U (scalarBound (d+1)) * ∑ i ∈ Finset.range (j+1), p.lengths i) := by
  simp only [plan,Lengths.make,Lengths.total,mul_assoc]

def coupled (pl : Lengths (↥S) t) (n : ℕ) (j : ℕ)
    (g : ↥S → U → Groundˣ) (r : ↥S → U) (μ : B → ℝ)
    (rank : ↥S → B → Fin (3*pl.N)) (ξ : ScalarLaw omegaK e t) :=
  ∃ scale : ↥S → Groundˣ,
    Nonempty (Coupling ξ.p (targetLaw μ (pl.q U j)) (fun a x =>
      ∀ v : ↥S, placeNorm v.val ((scale v:Ground)*a.val /
        (wordTarget rank g r (pl.radial j) v x).val - 1) ≤ (n:ℝ)⁻¹) t)

/-- Required precision for every stage determined by the amplitude lengths. -/
def precisionAt (pl : Lengths (↥S) t) (U : Type*) [Fintype U] (n j : ℕ) :=
  leadNeed S U pl.lengths (j+1) (pl.radial j) pl.N n

def depthAt (pl : Lengths (↥S) t) (U : Type*) [Fintype U] (e m j : ℕ) :=
  max (e+2) (leadDepth (↥S) U pl.lengths (j+1) (pl.radial j) pl.N m) + 1

structure SingleExperiments (pl : Lengths (↥S) t) (T : Table Ground)
    (o : Offer Groundˣ J) (g : ↥S → U → Groundˣ) (r : ↥S → U) (n e : ℕ) : Prop where
  common : ∀ j < pl.stages,
    PairExperiment T o (coupled (e := e) pl n j g r (commonLevels pl.N) (fun _ a => a))
  separate : ∀ j < pl.stages,
    PairExperiment T o (coupled (e := e) pl n j g r
      (separateLevels (↥S) pl.N) (fun v a => a v))

variable {φ : ↥S → Groundˣ → Groundˣ}
  (g : ↥S → U → Groundˣ) (sign r : ↥S → U)
  (hd : primeP ≤ d) (hg : ∀ v a, RatFunc.C (g v a).val ∈ opSet omegaK d)
  (hs : ∀ v, g v (sign v) = -1)
  (hr : ∀ v, 2 ≤ placeNorm v.val (g v (r v)).val)
  (hn : 100 ≤ n) (l : Lifts S d h m φ)

include hd hg hs hr hn l in
set_option maxHeartbeats 900000 in
theorem prepared_at (pl : Lengths (↥S) t)
    (length : ∀ j, n + 2*(radiusCost U (scalarBound (d+1)) *
      ∑ i ∈ Finset.range (j+1), pl.lengths i) ≤ pl.radial j)
    (prec : ∀ j < pl.stages, precisionAt pl U n j ≤ h)
    (tests : ∀ j < pl.stages, testsAt o S (depthAt pl U e m j) (n:ℝ)⁻¹)
    (samples : SingleExperiments pl T o g r n e) :
    pl.Prepared (liftedGen φ g) sign r T o omegaK e := by
  intro j hj
  constructor
  · apply experiment_mono (samples.common j hj)
    rintro q ⟨s,c⟩
    unfold Lengths.CommonTarget Common Pairs Lengths.x
    exact match_cast (matched_words (S := S) (B := Fin (3*pl.N)) (N := pl.N) (o := o)
      (L := pl.lengths) (j := j+1) (M := pl.radial j)
      (μ := targetLaw (commonLevels pl.N) (pl.q U j)) (q := q)
      (fun _ a => a) g sign r hd hg hs hr hn (length j) l
      (prec j hj) s c (tests j hj))
  apply experiment_mono (samples.separate j hj)
  rintro q ⟨s,c⟩
  unfold Lengths.SeparateTarget Separate Pairs Lengths.x
  exact match_cast (matched_words (S := S) (B := ↥S → Fin (3*pl.N)) (N := pl.N) (o := o)
    (L := pl.lengths) (j := j+1) (M := pl.radial j)
    (μ := targetLaw (separateLevels (↥S) pl.N) (pl.q U j)) (q := q)
    (fun v a => a v) g sign r hd hg hs hr hn (length j) l
    (prec j hj) s c (tests j hj))

include hd hg hs hr hn l in
theorem prepared (ht : 0 < t)
    (prec : ∀ j < (plan S U d n ht).stages, precisionAt (plan S U d n ht) U n j ≤ h)
    (tests : ∀ j < (plan S U d n ht).stages,
      testsAt o S (depthAt (plan S U d n ht) U e m j) (n:ℝ)⁻¹)
    (samples : SingleExperiments (plan S U d n ht) T o g r n e) :
    (plan S U d n ht).Prepared (liftedGen φ g) sign r T o omegaK e :=
  prepared_at g sign r hd hg hs hr hn l (plan S U d n ht)
    (fun j => (plan_eq S U d n ht j).symm.le) prec tests samples

#print axioms plan_eq
#print axioms prepared
end ConcreteF.TriEnergy.Spectral
