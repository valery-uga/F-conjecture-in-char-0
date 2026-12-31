import SpectralRadial
import SpectralPrepared

/-!
# A finite prescription of the horizontal comparison tests

The generators are the complete list of bounded-depth units. The
precision includes every stage of the power experiments. One simultaneously
chosen family of lifts works for every selected minimizer and table. The
only arithmetic estimate for the scalar laws still required by this
comparison is the one-sample coupling in SingleExperiments.
-/

open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.TriEnergy.Tree ConcreteF.TriEnergy.Signed ConcreteF.CRT
open RationalSections.Localization (PrimeOf AllPlaces placeNorm)
noncomputable section
namespace ConcreteF.TriEnergy.Spectral

variable {J U : Type*} [Fintype U] {S : Places}
    {t : ℝ} {e d n : ℕ}

def ampPrecision (pl : Lengths (↥S) t) (U : Type*) [Fintype U] (n : ℕ) :=
  1 + (Finset.range pl.stages).sup (precisionAt pl U n)

def beforeLift (pl : Lengths (↥S) t) (U : Type*) [Fintype U] (n d : ℕ) :=
  d + 1 + S.card + n + ampPrecision pl U n

def requestDepth (pl : Lengths (↥S) t) (U : Type*) [Fintype U] (n d e : ℕ) :=
  let m := liftAt (beforeLift pl U n d)
  max (ExplicitCurve.E m)
      ((Finset.range pl.stages).sup (depthAt pl U e m))

variable {T : Table Ground} {o : Offer Groundˣ J}

theorem testsAt.mono {a b : ℕ} {δ : ℝ}
    (tests : testsAt o S b δ) (le : a ≤ b) : testsAt o S a δ :=
  fun u hu win => tests u (hu.mono le) win

structure PlaceInput (S : Places) (d n : ℕ) : Prop where
  start : primeP ≤ d
  fine : 100 ≤ n
  cap : ∀ u : PrimeOf Ground, Sum.inr u ∈ S → Ideal.absNorm u.asIdeal + 1 ≤ d

theorem PlaceInput.two (a : PlaceInput S d n) : 2 ≤ d :=
  primeP_prime.two_le.trans a.start

variable [Nonempty ↥S]

set_option maxHeartbeats 700000 in
/-- The chosen lift and its cost bound need no information from T.
The second conclusion discharges the product test and both common and
separate matched experiments under the stated one-draw hypotheses. -/
theorem choose_generators (a : PlaceInput S d n) (ht : 0 < t)
    {Y : Cut (↥S) → Finset Groundˣ} (hY : Eligible S d n Y) (e : ℕ) :
    let pl := plan S (Gen d) d n ht
    let m := liftAt (beforeLift pl (Gen d) n d)
    ∃ φ : ↥S → Groundˣ → Groundˣ,
      Lifts S d (ampPrecision pl (Gen d) n) m φ ∧
      (∀ v, liftNeeded Y φ v ⊆ generators (liftedGen φ (basisGen S d)) v) ∧
      ∀ (o : Offer Groundˣ J), testsAt o S (requestDepth pl (Gen d) n d e) (n:ℝ)⁻¹ →
        requested Y φ ⊆ o.tests ∧
        ∀ T : Table Ground,
          SingleExperiments pl T o (basisGen S d) (radiusGen a.two a.cap) n e →
          pl.Prepared (liftedGen φ (basisGen S d)) (signGen a.two) (radiusGen a.two a.cap)
            T o omegaK e := by
  intro pl m
  let x := beforeLift pl (Gen d) n d
  let h := ampPrecision pl (Gen d) n
  have pos : 0 < h := Nat.add_pos_left Nat.zero_lt_one _
  have hs : 0 < S.card := by simpa using (Fintype.card_pos (α := ↥S))
  have hn : 0 < n := (by decide : 0 < 100).trans_le a.fine
  have dx : d+1 ≤ x := by unfold x beforeLift; omega
  have sx : S.card ≤ x := by unfold x beforeLift; omega
  have nx : n ≤ x := by unfold x beforeLift; omega
  have hx : h ≤ x := Nat.le_add_left _ _
  have norm (v : PrimeOf Ground) (hv : Sum.inr v ∈ S) :
      Ideal.absNorm v.asIdeal ≤ ExplicitCurve.P x :=
    ((Nat.le_succ _).trans ((a.cap v hv).trans ((Nat.le_succ _).trans dx))).trans
      (ExplicitCurve.P.grows _)
  obtain ⟨φ,L,_,inc⟩ := finite_lifts a.start dx hs sx hn nx pos
    (hx.trans (ExplicitCurve.E.grows _)) norm hY
  refine ⟨φ,L,basisGen_covers hY φ,fun o tests => ⟨?_,?_⟩⟩
  · intro u hu
    obtain ⟨small,win⟩ := inc u hu
    have sm : Budget omegaK (ExplicitCurve.E m) u := small
    have lx : ExplicitCurve.E m ≤ requestDepth pl (Gen d) n d e :=
      Nat.le_max_left (ExplicitCurve.E m) ((Finset.range pl.stages).sup (depthAt pl (Gen d) e m))
    refine tests u (sm.mono lx) ?_
    intro v
    have p : 0 ≤ (n:ℝ)⁻¹ := by positivity
    exact (win _ v.property).trans (by linarith only [p])
  intro T samples
  have prec (j) (hj : j < pl.stages) : precisionAt pl (Gen d) n j ≤ h :=
    (Finset.le_sup (f := precisionAt pl (Gen d) n) (Finset.mem_range.mpr hj)).trans
      (Nat.le_add_left _ _)
  have ub : ((Finset.range pl.stages).sup (depthAt pl (Gen d) e m)) ≤ requestDepth pl (Gen d) n d e :=
    Nat.le_max_right (ExplicitCurve.E m) ((Finset.range pl.stages).sup (depthAt pl (Gen d) e m))
  have asks (j) (hj : j < pl.stages) : testsAt o S (depthAt pl (Gen d) e m j) (n:ℝ)⁻¹ :=
    tests.mono ((Finset.le_sup (f := depthAt pl (Gen d) e m)
      (Finset.mem_range.mpr hj)).trans ub)
  exact prepared (S := S) (n := n) (m := m) (h := h) (o := o) (e := e) (basisGen S d) (signGen a.two) (radiusGen a.two a.cap)
    a.start (fun v u => basisGen_small v u) (fun _ => rfl)
    (fun v => radial_ge v.val) a.fine L ht prec asks samples

#print axioms choose_generators
end ConcreteF.TriEnergy.Spectral
