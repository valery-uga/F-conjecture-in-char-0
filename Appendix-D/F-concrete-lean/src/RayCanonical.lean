import RayChosen
import RayCountCombined
import RayInitialTolerance

/-!
# The quantitative two-ray estimate on the given table

This is Note D (2), in canonical coordinates and with any bounded
ambient chart. Its only table hypotheses are finite height tests and
the bound on the size of the expanded core.
-/
open scoped Classical
open ExplicitCurve (P E)
open RationalSections.Compactness (Paint)
open ConcreteF.Final ConcreteF.Windows ConcreteF.Motions
open ConcreteF.RayInitial
open ConcreteF.MoveVertex (repeats tolerance Amplitudes)
open ConcreteF.Windows.Two
noncomputable section
namespace ConcreteF.RayStage
set_option maxHeartbeats 1250000
set_option maxRecDepth 4500

variable {T : Table Ground} {u n a b r : ℕ} {q : ℝ}
    {x x' z z' : Ground} {m : Posn Ground}

theorem canonical (hu : 256 ≤ u) (hq : q/256 = (u:ℝ)⁻¹)
    (w : Space T (outer u) a b n) (hm : small omegaK u m)
    (p : Paint) (nz : Amplitudes x x' z z')
    (cx : At u x) (cx' : At u x') (cz : At u z) (cz' : At u z') :
    mass T.wt (fun j => canonicalEvent n x x' z z' (inChart T m p j)) < q := by
  by_contra! start
  obtain ⟨seq,i,hi,ctrl,⟨B⟩⟩ := stage hu hq w p
  have dep := bounded hu hi
  have dirs : ∀ v ∈ B.V, At (outer u) v := fun v hv => (B.vsmall _ hv).rise dep
  have many : 2 ≤ B.V.card := by
    have low := hu.trans B.hb
    have count := B.card
    omega
  have le := outer_large u
  obtain ⟨inc,high⟩ := entry many dirs seq.final (cx.rise le) (cz.rise le)
    nz (hm.mono le) w.rays w.loaded start
  have all := Anchors.of_moves (seq.anchors i hi) nz cx cx' cz cz'
  exact (not_lt_of_ge high) (RayCount.combined B seq.final dep w.enter w.enough
    w.early w.less w.test w.size all inc ctrl)

theorem canonical_bound (hu : 256 ≤ u) (hq : tolerance r/256 = (u:ℝ)⁻¹)
    (charge : 4*r+repeats r+22 ≤ u) (w : Space T (outer u) a b n) :
    CanonicalInput T (4*r+repeats r+22) n r := by
  intro m hm p x x' z z' nz cx cx' cz cz'
  exact (canonical hu hq w (hm.mono charge) p nz (opSet_mono _ charge cx)
    (opSet_mono _ charge cx') (opSet_mono _ charge cz) (opSet_mono _ charge cz')).le

theorem canonical_on_core (hr : 100 ≤ r) (core : Core T) (paid : jump 26 (unitSize r) ≤ n)
    (room : n ≤ actionDepth) : CanonicalInput T (4*r+repeats r+22) n r :=
  canonical_bound (unit_ge r) (unit_rate r) (unit_chart hr)
    (sizes (unit_ge r) core paid room)

#print axioms canonical
#print axioms canonical_on_core
end ConcreteF.RayStage
