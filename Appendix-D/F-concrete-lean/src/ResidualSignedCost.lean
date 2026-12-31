import ResidualSpectralCost
import ResidualSides
import CRTLatticePlan

/-!
# The signed tree fits the same hierarchy as the row tree

For an external depth d we choose a size large enough for every target,
every lift and the two laws at all amplitude stages. The usual schedule
can then be run once. The extra ratio tests are chosen after the common
bound on the scalar laws is known.
-/
open scoped Classical NumberField
open NumberField ExplicitCurve
open ConcreteF.CRT ConcreteF.CRT.Lattice
open ConcreteF.Final ConcreteF.TriEnergy.Tree ConcreteF.TriEnergy.Signed
open ConcreteF.TriEnergy.Spectral
noncomputable section
namespace ConcreteF.TriEnergy.Residual.FixedField
set_option exponentiation.threshold 2048
set_option maxRecDepth 4700
set_option maxHeartbeats 1300000
attribute [local irreducible] ConcreteF.dimD ConcreteF.primeP

def amplitudeSize (d : ℕ) := E (E (E d))
def signedSize (d : ℕ) := five (amplitudeSize d)
def horizontalPlan (x d : ℕ) {t : ℝ} (ht : 0 < t) :=
  Spectral.plan (sites x) (Gen d) d (precision x) ht

variable {t : ℝ} {x d e A : ℕ} {K : Size}

theorem amplitude_grows (d : ℕ) : d ≤ amplitudeSize d :=
  (E.grows _).trans ((E.grows _).trans (E.grows _))

theorem signed_grows (d : ℕ) : d ≤ signedSize d :=
  (amplitude_grows _).trans ((E.grows _).trans ((E.grows _).trans (five_ge _)))

theorem signed_room (K : Size) (h : ℕ) (big : primeP ≤ x) :
    let F := treeCost K h
    let b := F (E x)
    let y := signedSize (K b)
    E (H 0 F y)+1 ≤ treeCost K (h+1) x := by
  intro F b y
  let G := H 0 F
  have low := big.trans ((E.grows x).trans (F.grows _))
  have cap : K b ≤ G b :=
    (treeCost_le K h b).trans ((F.mono (E.grows _)).trans (tick_first F _))
  have cost : primeP ≤ G b := low.trans (G.grows b)
  have amp : amplitudeSize (K b) ≤ G (G b) := by
    refine (E.mono (E.mono (E.mono cap))).trans ?_
    exact ((E.grows _).trans (E.grows _)).trans (five_paid F cost)
  have bound : y ≤ G (G (G b)) :=
    (five_paid F (low.trans ((K.grows _).trans (amplitude_grows _)))).trans (G.mono amp)
  have raw : H 0 F y ≤ G (G (G (G b))) := G.mono bound
  have high := low.trans ((K.grows _).trans ((signed_grows _).trans (G.grows _)))
  have step : E (H 0 F y) ≤ G (G (G (G (G b)))) :=
    (F.grows _).trans ((tick_first F _).trans (G.mono raw))
  have l : 5 ≤ x := (by decide : 5 ≤ 100).trans (budget100 big)
  exact (succ_room (high.trans (E.grows _))).trans
    ((E.mono step).trans (treeCost_room K h big l))

structure Paid (x d : ℕ) {t : ℝ} (ht : 0 < t) : Prop where
  place : PlaceInput (sites x) d (precision x)
  wide : E x ≤ d
  scalar : scalarBound primeP ≤ signedSize d
  slots : ∀ v, Sum.inr v ∈ sites x → Ideal.absNorm v.asIdeal ≤ signedSize d
  words : ∀ j < (horizontalPlan x d ht).stages,
    (wordSize (horizontalPlan x d ht) (Gen d) d (precision x) j)^4 ≤ signedSize d
  tests : ∀ e, signedSize d ≤ e →
    requestDepth (horizontalPlan x d ht) (Gen d) (precision x) d e ≤ E e

theorem paid (big : primeP ≤ x) (ht : 0 < t) (tol : t⁻¹ ≤ x) (wide : E x ≤ d) :
    Paid x d ht := by
  have step := (amplitude_grows d)
  have low := (E.grows x).trans wide
  have hd := big.trans low
  have hc := hd.trans step
  have prec := ((precision_upper big).trans wide).trans step
  have card := ((sites_card big).trans wide).trans step
  have caps : PlanCaps (horizontalPlan x d ht) (Gen d) (amplitudeSize d) :=
    plan_caps_E big ht tol wide le_rfl
  have bound : E d ≤ signedSize d :=
    ((E.grows _).trans (E.grows _)).trans
      ((E.grows _).trans ((E.grows _).trans (five_ge _)))
  have sb := (scalarWithin (Nat.le_refl primeP) hd).pay
    (primeP_prime.pos.trans_le hd)
  exact ⟨placeInput big ((succ_room big).trans wide),wide,sb.trans bound,
    fun v hv => ((sites_fin _ _).mp hv).trans (low.trans (signed_grows _)),
    fun _ hj => caps.words hd prec step hj,
    fun _ he => caps.requests hc card prec step he⟩

#print axioms signed_room
#print axioms paid
end ConcreteF.TriEnergy.Residual.FixedField
