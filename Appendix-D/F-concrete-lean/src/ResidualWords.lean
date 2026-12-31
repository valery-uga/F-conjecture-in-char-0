import ResidualPair
import SpectralPrepared

/-!
# Both signed leading-ratio experiments from one schedule

The amplitude word and the level power have controlled expression
depths. Their product therefore defines actual target boxes at all
places. A common schedule supports all stages and both choices of
level law, with identical row weights at every stage.
-/
open scoped Classical NumberField
open NumberField RationalSections ExplicitCurve MeasureTheory
open ConcreteF.CRT ConcreteF.CRT.Lattice
open ConcreteF.Final ConcreteF.TriEnergy.Tree ConcreteF.TriEnergy.Signed
open ConcreteF.TriEnergy.Spectral
noncomputable section
namespace ConcreteF.TriEnergy.Residual.FixedField
set_option exponentiation.threshold 2048
set_option maxRecDepth 4900
set_option maxHeartbeats 380000
attribute [local irreducible] ConcreteF.dimD ConcreteF.primeP

theorem law_cast {A : Type} {a b : Fintype A} {w : A → ℝ} (h : @IsLaw A a w) :
    @IsLaw A b w := by
  have same : b = a := Subsingleton.elim _ _
  rw [same]
  exact h

variable {S : Places} {U X I J : Type} [Fintype U] [Fintype X] [Fintype I]
    [LinearOrder I] [Nonempty I] {o : Offer Groundˣ J} {t : ℝ} {A C d n e j : ℕ}

def wordDepth (pl : Lengths (↥S) t) (U : Type) [Fintype U] (d j : ℕ) :=
  amplitudeDepth U pl.lengths (j+1) d + pl.radial j * (3*pl.N) + 1

def wordSize (pl : Lengths (↥S) t) (U : Type) [Fintype U] (d n j : ℕ) :=
  max primeP (max n (scalarBound (wordDepth pl U d j)))

variable (pl : Lengths (↥S) t) (g : ↥S → U → Groundˣ) (r : ↥S → U)
    (rank : ↥S → X → Fin (3*pl.N))

theorem word_ge (pl : Lengths (↥S) t) (U : Type) [Fintype U] (d j : ℕ) :
    d ≤ wordDepth pl U d j :=
  (amplitudeDepth_ge U pl.lengths (j+1) d).trans
    ((Nat.le_add_right _ _).trans (Nat.le_succ _))

omit [Fintype X] in
theorem word_depth (hg : ∀ v a, RatFunc.C (g v a).val ∈ opSet omegaK d)
    (v : ↥S) (x : Targets X (↥S) (Amp U pl.lengths (j+1))) :
    Budget omegaK (wordDepth pl U d j) (wordTarget rank g r (pl.radial j) v x) := by
  have h : ∀ a, Budget omegaK d (g v a) := hg v
  have amp := ampWord_depth h pl.lengths (j+1) (x.2 v)
  have radial := (h (r v)).pow (pl.radial j * (rank v x.1).val)
  unfold wordDepth wordTarget levelValue
  exact (amp.mono (Nat.le_add_right _ _)).mul
    (radial.mono (Nat.add_le_add (amplitudeDepth_ge _ _ _ _)
      (Nat.mul_le_mul_left _ (rank v x.1).isLt.le)))

omit [Fintype X] in
theorem word_aim (hd : primeP ≤ d)
    (hg : ∀ v a, RatFunc.C (g v a).val ∈ opSet omegaK d) :
    AimBound (wordTarget (L := pl.lengths) (j := j+1) rank g r (pl.radial j))
      (wordSize pl U d n j) :=
  aim_of_depth (hd.trans (word_ge pl U d j)) (le_max_left _ _)
    ((le_max_right _ _).trans (le_max_right _ _)) (word_depth pl g r rank hg)

variable
    (s : Schedule I o t A C) (co : scalarBound primeP ≤ A)
    (hd : primeP ≤ d) (hg : ∀ v a, RatFunc.C (g v a).val ∈ opSet omegaK d)
    (hn : 0 < n) (sites : ∀ v, Sum.inr v ∈ S → Ideal.absNorm v.asIdeal ≤ A)
    (paid : ∀ j < pl.stages, (wordSize pl U d n j)^4 ≤ A)
    (depth : supportDepth (E C) ≤ e)

include s co hd hg hn sites paid depth in
theorem Schedule.word_pair (T : Table Ground) {μ : X → ℝ} (law : IsLaw μ)
    (hj : j < pl.stages) :
    PairExperiment T o (coupled (e := e) pl n j g r μ rank) := by
  have weights : IsLaw (targetLaw μ (pl.q U j)) :=
    tensor_law law (law_cast (prodLaw_law (pl.law U j)))
  have precision : n ≤ wordSize pl U d n j :=
    (le_max_left _ _).trans (le_max_right _ _)
  exact s.pair co (word_aim pl g r rank hd hg) weights (paid j hj)
    sites hn precision depth T

include s co hd hg hn sites paid depth in
theorem Schedule.singleExperiments (T : Table Ground) :
    SingleExperiments pl T o g r n e := by
  constructor
  · intro k hk
    exact s.word_pair (X := Fin (3*pl.N)) (j := k) pl g r (fun _ a => a) co hd hg hn sites paid depth T
      (commonLevels_law pl.npos) hk
  intro k hk
  exact s.word_pair (X := ↥S → Fin (3*pl.N)) (j := k) pl g r (fun v a => a v) co hd hg hn sites paid depth T
    (law_cast (separateLevels_law (↥S) pl.npos)) hk

#print axioms word_depth
#print axioms Schedule.word_pair
#print axioms Schedule.singleExperiments
end ConcreteF.TriEnergy.Residual.FixedField
