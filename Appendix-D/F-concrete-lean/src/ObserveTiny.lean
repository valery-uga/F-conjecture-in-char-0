import ObserveGrid
/-! A uniform bound for the three interpolation coefficients at all places. -/
open scoped Classical
open ConcreteF.CRT ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy.Signed
open RationalSections RationalSections.LabelHeight
open RationalSections.Localization (AllPlaces placeNorm)
open RatFunc (C)
open ExplicitCurve (P E)
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {x : ℕ} {a b c : Ground}
variable {m d : ℕ} {A : Type} {v : AllPlaces Ground} {s : ℕ}
    {u y z : A → Ground} {linear starred : Bool}

open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.TriEnergy
variable {N : ℕ}
variable {T : Table Ground} {g : Posn Ground} {f : T.Point → ℝ} {δ : ℝ}
variable {B : ℕ} {h l : RatFunc Ground}
open Fluct (anchorMatrix)
variable {r σ : Ground} {X Y Z u : RatFunc Ground}
open Fluct (delta trip digits independent)
open RationalSections.FourShifts (Triple)
variable {H M K : ℕ}
open ConcreteF.CRT.Lattice
def tinyDepth (B H M : ℕ) := E (E (gridDepth B H M))

theorem line_grows (B : ℕ) : E B ≤ lineDepth B :=
  (E.grows _).trans (Nat.le_add_right _ 2)

theorem grid_high (B H M : ℕ) : E B ≤ gridDepth B H M :=
  (line_grows B).trans ((Nat.le_add_right _ 6).trans (grid_grows _ _ _))

theorem tiny_grows (B H M : ℕ) : gridDepth B H M ≤ tinyDepth B H M :=
  (E.grows _).trans (E.grows _)

def Tiny (B H M : ℕ) (σ : Ground) :=
  σ ≠ 0 ∧ C σ ∈ opSet omegaK (tinyDepth B H M) ∧
    ∀ v ∈ sites B, ∀ t : Ground, C t ∈ opSet omegaK (gridDepth B H M) →
      placeNorm v (t*σ) ≤ (E B:ℝ)⁻¹

theorem tiny (big : primeP ≤ B) (H M : ℕ) : ∃ σ, Tiny B H M σ := by
  let d := gridDepth B H M
  have high : E B ≤ d := grid_high _ _ _
  have bd := (E.grows _).trans high
  have large := big.trans bd
  have de := E.grows d
  have p := primeP_prime.pos.trans_le large
  have q := p.trans_le de
  have price : scalarBound d * E B ≤ E d := by
    have h := Within.start (primeP_prime.two_le.trans large) high
    exact ((scalarWithin large le_rfl).mul h).pay (by have := Regular.p100 large; omega)
  obtain ⟨s,av,mem,small⟩ := weak_step (large.trans de) le_rfl q (P.grows _) (sites B)
    (fun v hv => ((Residual.FixedField.sites_fin B _).mp hv).trans (bd.trans (de.trans (P.grows _))))
    (fun _ => 0) (fun _ _ => by rw [map_zero]; exact opSet_zero _ _) {0}
    (by rw [Finset.card_singleton]; exact q.trans_le (P.grows _))
  refine ⟨s,by simpa using av,mem,?_⟩
  intro v hv t ht
  have lo : placeNorm v s ≤ (E d:ℝ)⁻¹ := by simpa using (small v hv).le
  have eb := primeP_prime.pos.trans_le (big.trans (E.grows _))
  rw [map_mul]
  refine (mul_le_mul (ground_at large ht v) lo ((placeNorm v).nonneg _) (Nat.cast_nonneg _)).trans ?_
  rw [←div_eq_mul_inv,←one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast price

#print axioms tiny
end ConcreteF.Windows.Observe
