import CRTLatticeError
import ResidualProductPrincipal

/-!
# Principal change of cells on the product of the actual completions

Each archimedean coordinate has the normalized probability on its closed
disc, and each finite coordinate the additive Haar probability on its
closed ball. Every idele gives a finite law on the lattice labels. The
interior test for a change of principal scalar follows from the four
coordinate error inequalities.
-/
open scoped Classical NumberField
open NumberField MeasureTheory RationalSections
open RationalSections.Localization (completed_proper local_ultrametric)
open ConcreteF.TriEnergy.Residual
open ConcreteF.Final (flag)
noncomputable section
namespace ConcreteF.CRT.Lattice
set_option exponentiation.threshold 2048
set_option maxRecDepth 3900
set_option maxHeartbeats 1700000
attribute [local irreducible] ConcreteF.dimD ConcreteF.primeP

scoped instance localMeasurable (v : Place) : MeasurableSpace (Local v) := borel _
scoped instance localBorel (v : Place) : BorelSpace (Local v) := ⟨rfl⟩
scoped instance localProper (v : Place) : ProperSpace (Local v) := completed_proper (.inr v)
scoped instance localUltra (v : Place) : IsUltrametricDist (Local v) := local_ultrametric v

variable {P : Finset Place} {M N : ℕ}
    (c : ComplexArch) (R : InfinitePlace Ground → ℝ) (d : Locals P) (S : ↥P → ℝ)
    (hS : ∀ v, 0 < S v)

/-- The concrete product probability of Note E. -/
def box : Measure (Space P) :=
  boxLaw (K := fun v : ↥P => Local v.val) c R d S hS

theorem box_probability (hR : ∀ v, 0 < R v) : IsProbabilityMeasure (box c R d S hS) :=
  boxLaw_probability (K := fun v : ↥P => Local v.val) c R d S hS hR

theorem box_samples (hR : ∀ v, 0 < R v) (hm : 0 < M) (hn : 0 < N) (h : Idele P) :
    FiniteSamples (box c R d S hS) (r hm hn h) :=
  boxLaw_finiteSamples (K := fun v : ↥P => Local v.val) c R d S hS hR (r_compact hm hn h)

theorem box_resc_samples (hR : ∀ v, 0 < R v) (hm : 0 < M) (hn : 0 < N)
    (h : Idele P) {a : Ground} (ha : a ≠ 0) :
    FiniteSamples (box c R d S hS) (rescRound hm hn h a) :=
  boxLaw_finiteSamples (K := fun v : ↥P => Local v.val) c R d S hS hR (resc_compact hm hn h ha)

theorem box_profile (hR : ∀ v, 0 < R v) (hm : 0 < M) (hn : 0 < N)
    (suit : Suitable P M) : ∃ U, (scale P hm hn suit).Realizes (box c R d S hS) U := by
  have _ := box_probability c R d S hS hR
  exact Scale.exists_profile _ (box_samples c R d S hS hR hm hn)

/-- A single archimedean test bounds every atom. -/
theorem box_atom (hR : ∀ v, 0 < R v) (hm : 0 < M) (hn : 0 < N) (suit : Suitable P M)
    (h : Idele P) {μ : Law Ground} (rep : Atomic (box c R d S hS) (r hm hn h) μ)
    (v : InfinitePlace Ground) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1)
    (size : archError M N h v ≤ δ * R v) (l : Ground) :
    μ.eval (fun x => flag (x = l)) ≤ δ :=
  boxLaw_atom (K := fun v : ↥P => Local v.val) c R d S hS hR h0 h1
    (r_cells hm hn suit h) rep v (fun x => (r_arch hm hn h x v).trans size) l

theorem box_principal (hR : ∀ v, 0 < R v) (hm : 0 < M) (hn : 0 < N)
    (suit : Suitable P M) (h : Idele P) {a : Ground} (ha : a ≠ 0)
    (support : Supported P a) {μ : Law Ground}
    (rep : Atomic (box c R d S hS) (r hm hn h) μ)
    {δ t : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1/2)
    (ht : 8*Fintype.card (InfinitePlace Ground)*δ ≤ t)
    (ar : ∀ v, archError M N h v ≤ δ * R v)
    (as' : ∀ v, archError M N (h * principal P ha) v ≤ δ * R v)
    (fr : ∀ v, finiteError M h v ≤ S v)
    (fs : ∀ v, finiteError M (h * principal P ha) v ≤ S v) :
    Scale.Principal t (box c R d S hS) (r hm hn h) a (stretch P a) := by
  let _ : Countable Ground := OneField.countable
  exact boxLaw_principal (K := fun v : ↥P => Local v.val) c R d S hS hR h0 h1 ht ha
    (r_cells hm hn suit h) (resc_cells hm hn suit h ha support) rep
    (box_resc_samples c R d S hS hR hm hn h ha)
    (fun x v => (r_arch hm hn h x v).trans (ar v))
    (fun x v => (resc_arch hm hn h ha x v).trans (as' v))
    (fun x v => (r_fin hm hn h x v).trans (fr v))
    (fun x v => (resc_fin hm hn h ha x v).trans (fs v))

#print axioms box_profile
#print axioms box_atom
#print axioms box_principal
end ConcreteF.CRT.Lattice
