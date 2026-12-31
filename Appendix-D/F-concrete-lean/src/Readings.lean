import AlignmentRates

/-!
# Numerical inputs for the two readings of a place

This formulation asks only for positive functions and their coverage
and motion. It uses no variable elimination of a tower bound. All the
row and CRT tests, and both coefficient plane lists, are priced here.
-/
open scoped Classical
open ExplicitCurve (P E)
open RationalSections RationalSections.LabelHeight RationalSections.Localization
open ConcreteF.Final ConcreteF.Physical ConcreteF.SecondChart ConcreteF.TriEnergy
open ConcreteF.TriEnergy.Positive
noncomputable section
namespace ConcreteF.Windows
set_option maxHeartbeats 960000
set_option maxRecDepth 4096
variable {V : Type*} {T : Table Ground} {u x y : ℕ} {a : First T x}

theorem raise_bound {I : Type*} [Fintype I] {f : I → T.Point → ℝ}
    {U : I → Finset (Posn Ground)} {v w : ℝ}
    (hf : Family T f U v) (pos : 0 ≤ v) (le : v ≤ w) : Family T f U w := by
  obtain ⟨r,m,h⟩ := hf.motion
  exact ⟨hf.finite,hf.pos,hf.size,⟨r,m.trans (pow_le_pow_left₀ pos le _),h⟩⟩

structure Readings (T : Table Ground) (B : Finset (RatFunc Ground))
    (h : RatFunc Ground) (left right : V → T.Active → Prop) (start : ℕ) where
  u : ℕ
  large : start ≤ u
  cost : u ≤ depth 999993
  τ : ℝ
  lower : (u:ℝ)⁻¹ ≤ τ
  upper : τ ≤ 1
  b : ℕ
  width : 0 < b ∧ b ≤ Price.limit u
  places : Finset (AllPlaces Ground)
  coarse : ∀ v : PrimeOf Ground, Sum.inr v ∈ places →
    Ideal.absNorm v.asIdeal ≤ P (Price.limit u)
  idPlace : V → ↥places
  f : ↥places → T.Point → ℝ
  g : ↥places → T.Point → ℝ
  familyL : Family T f (singles (Row.motion h) places (Price.tests u) b)
    (((Price.need u:ℝ)^8)⁻¹)
  familyR : Family T g (singles (Row.motion h) places (Price.tests u) b)
    (((Price.need u:ℝ)^8)⁻¹)
  coverL : mass T.wt (fun p => Cert B (T.colors p) ∧
    ∃ v, left v p ∧ f (idPlace v) (row T T.core p) < τ) ≤ 2*tol
  coverR : mass T.wt (fun p => Cert B (T.colors p) ∧
    ¬ ∃ j, τ ≤ g j (row T T.core p) ∧ ∀ v, idPlace v = j → right v p) ≤ 3*tol

namespace Readings
variable {B : Finset (RatFunc Ground)} {h : RatFunc Ground} {start : ℕ}
    {L R : V → T.Active → Prop}
    (r : Readings T B h L R start)

theorem paid : Price.tests r.u ≤ depth 999994 := Price.room r.cost

def toAlignment (hp : primeP ≤ start)
    (labels : B ⊆ opSet omegaK (start+2)) (linear : ∀ z ∈ B, isSection z)
    (dir : h ∈ opSet omegaK (start+2)) (line : isSection h) (nz : h ≠ 0) :
    Alignment T B h L R := by
  have lo := hp.trans r.large
  have j := Price.large lo
  have q : start + 2 ≤ P r.u := by
    have k := r.large
    exact (show start + 2 ≤ r.u + 9 by omega).trans (plus_nine (by omega))
  have exactRate := Price.rates lo r.lower
  exact {
    τ := r.τ
    pos := lt_of_lt_of_le (inv_pos.mpr (Nat.cast_pos.mpr (by omega))) r.lower
    top := r.upper
    x := P r.u
    y := Price.limit r.u
    b := r.b
    small := labels.trans (opSet_mono _ q)
    linear := linear
    direction := opSet_mono _ q dir
    line := line
    nz := nz
    first := lo.trans (P.grows _)
    enough := Price.enough lo r.lower
    room := Price.action r.cost
    budget := P.grows _
    size := exactRate.2
    width := r.width
    places := r.places
    coarse := r.coarse
    idPlace := r.idPlace
    f := r.f
    g := r.g
    familyL := raise_bound r.familyL (by positivity) exactRate.1
    familyR := raise_bound r.familyR (by positivity) exactRate.1
    coverL := r.coverL
    coverR := r.coverR
  }

end Readings

namespace Second
variable (b : Second a y)

theorem prime_late : primeP ≤ late b.clock :=
  a.enough.trans (b.init_le.trans (middle_le _))

theorem side_fit : b.scales.d+8 ≤ late b.clock :=
  (show b.scales.d+8 ≤ b.nets.bound+9 by have := b.nets.depth; omega).trans b.caller_bound

theorem old_fit : y ≤ late b.clock := b.enters.trans (late_ge _)

def midFit (p : b.scales.Draw) (t : TripleIndex)
    (r : Readings T (plane y) RatFunc.X (b.transportMid p t) b.M (late b.clock)) :
    Alignment T (plane y) RatFunc.X (b.transportMid p t) b.M := by
  apply r.toAlignment b.prime_late
  · exact (plane_depth y).trans (opSet_mono _ (Nat.add_le_add_right b.old_fit 2))
  · intro z hz
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hz
    exact ⟨q.1,q.2,rfl⟩
  · exact opSet_X _ _
  · exact ⟨1,0,by simp [lin]⟩
  exact RatFunc.X_ne_zero

def parentFit (p : b.scales.Draw) (t : TripleIndex)
    (r : Readings T b.originalList (b.side p t) (b.transportParent p t) b.A (late b.clock)) :
    Alignment T b.originalList (b.side p t) (b.transportParent p t) b.A := by
  refine r.toAlignment b.prime_late ?_ b.original_linear ?_ (b.side_linear p t) (b.side_ne p t)
  · exact b.original_small.trans (opSet_mono _ (by have := b.caller_bound; omega))
  exact opSet_mono _ (b.side_fit.trans (Nat.le_add_right _ _)) (b.side_small p t)

structure Data : Prop where
  branches : ∀ p, mass T.wt (fun i => b.placeOdd p i ∧ ¬∃ t, b.casesAt p t i) ≤ allowance
  middle : ∀ p t, Nonempty (Readings T (plane y) RatFunc.X
    (b.transportMid p t) b.M (late b.clock))
  parent : ∀ p t, Nonempty (Readings T b.originalList (b.side p t)
    (b.transportParent p t) b.A (late b.clock))
  horizontal : b.scales.WindowRays T (probes b.clock) a.tag

variable {b}

theorem Data.witnesses (h : b.Data) : b.Witnesses where
  branches := h.branches
  middle p t := (h.middle p t).map (b.midFit p t)
  parent p t := (h.parent p t).map (b.parentFit p t)
  rays := b.rays_suffice h.horizontal

end Second

def FiniteData (T : Table Ground) :=
  ∀ x, Outer x → ∃ a : First T x, ∀ y, Inner a.clock y → ∃ b : Second a y, b.Data

theorem FiniteData.support (h : FiniteData T) : SupportedLocalization T := by
  intro x hx
  obtain ⟨a,s⟩ := h x hx
  refine ⟨a, fun y hy => ?_⟩
  obtain ⟨b,w⟩ := s y hy
  exact ⟨b,w.witnesses⟩

theorem positive_of_data (supply : ∀ T : Table Ground, Core T → FiniteData T) :
    checkProposed = true :=
  positive_of_witnesses (fun T core => (supply T core).support)

#print axioms Readings.toAlignment
#print axioms Second.Data.witnesses
#print axioms positive_of_data
end ConcreteF.Windows
