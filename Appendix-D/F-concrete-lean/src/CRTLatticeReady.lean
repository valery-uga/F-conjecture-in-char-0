import CRTLatticeAtlas
import CRTLatticeModulus

/-!
# One bounded, measurable rounding scheme on a saturated set of places

Start with all finite primes of residue characteristic ≤ Q, and specify
the reciprocal precision e. The resulting cell map satisfies the exact
hypotheses of the finite resampling lemma. All errors are pointwise, and
the depth of every output on a bounded target set is controlled before
a probability law or any analytic witnesses are chosen.
-/
open scoped Classical NumberField
open NumberField ExplicitCurve
open RationalSections.Localization (placeMap)
open ConcreteF.TriEnergy.Residual
noncomputable section
namespace ConcreteF.CRT.Lattice
set_option exponentiation.threshold 2048
set_option maxRecDepth 3900
set_option maxHeartbeats 710000
attribute [local irreducible] ConcreteF.dimD ConcreteF.primeP

def canonical (Q e : ℕ) (z : Space (below Q)) : Ground :=
  fullRound (below Q) (mesh_pos (below Q) e) (denominator_pos (below Q) e) z

theorem canonical_cells (Q e : ℕ)
    [MeasurableSpace (Space (below Q))] [BorelSpace (Space (below Q))] :
    Cells (integers (below Q)).toAddSubgroup
      (diagonal (below Q) (denominator (below Q) e)) (canonical Q e) :=
  atlas _ (mesh_pos (below Q) e) (denominator_pos (below Q) e) (mesh_suitable (below_saturated Q) e)

theorem canonical_arch (Q : ℕ) {e : ℕ} (he : 0 < e) (z : Space (below Q))
    (v : InfinitePlace Ground) :
    ‖z.1 v - v.embedding (canonical Q e z) / denominator (below Q) e‖ < (e:ℝ)⁻¹ :=
  (fullRound_arch_error (mesh_pos (below Q) e) (denominator_pos (below Q) e) z v).trans_lt
    (mesh_arch (below Q) he)

theorem canonical_finite (Q : ℕ) {e : ℕ} (he : 0 < e) (z : Space (below Q))
    (v : ↥(below Q)) :
    ‖z.2 v - placeMap (.inr v.val) (canonical Q e z)‖ < (e:ℝ)⁻¹ :=
  (fullRound_finite_error (mesh_pos (below Q) e) (denominator_pos (below Q) e) z v).trans_lt
    (mesh_finite he v)

theorem canonical_short {t Q e : ℕ} (ht : primeP ≤ t) (hq : Q ≤ P t) (ep : e ≤ P t)
    (z : Space (below Q)) (arch : ∀ v, ‖z.1 v‖ ≤ (E t : ℝ))
    (finite : ∀ v, ‖z.2 v‖ ≤ (E t : ℝ)) :
    RatFunc.C (canonical Q e z) ∈ opSet omegaK (E (E (E t))) := by
  obtain ⟨cap,m,n⟩ := mesh_budget ht hq ep
  exact fullRound_short (ht.trans (E.grows t)) cap (mesh_pos _ _) (denominator_pos _ _) m n z arch finite

theorem canonical_support {t Q e : ℕ} (ht : primeP ≤ t) (hq : Q ≤ P t) (ep : e ≤ P t)
    (S : Set (Space (below Q)))
    (arch : ∀ z ∈ S, ∀ v, ‖z.1 v‖ ≤ (E t : ℝ))
    (finite : ∀ z ∈ S, ∀ v, ‖z.2 v‖ ≤ (E t : ℝ)) :
    (canonical Q e '' S).Finite :=
  short_finite (fun z hz => canonical_short ht hq ep z (arch z hz) (finite z hz))

#print axioms canonical_cells
#print axioms canonical_short
#print axioms canonical_support
end ConcreteF.CRT.Lattice
