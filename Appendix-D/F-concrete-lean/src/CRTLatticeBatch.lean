import CRTLatticeRelative
import ResidualBatch

/-!
# A round of the experiment from successively chosen finite lists

After a list has been selected, every later request includes the primes
which could divide any constant in that list. A sufficiently small
relative error there forces the later constants to be units. Thus the
actual reserved sets are pairwise disjoint. The final ambient set of
places can be enlarged after all these requests.
-/
open scoped Classical NumberField
open NumberField RationalSections ExplicitCurve
open RationalSections.Localization (placeNorm placeMap norm_placeMap)
open ConcreteF.CRT ConcreteF.CRT.Lattice
open ConcreteF.TriEnergy.Residual.Reservation (Bounded Integral)
open ConcreteF.Final
noncomputable section
namespace ConcreteF.TriEnergy.Residual.FixedField
set_option exponentiation.threshold 2048
set_option maxRecDepth 4300
set_option maxHeartbeats 1400000
attribute [local irreducible] ConcreteF.dimD ConcreteF.primeP

def priorSet (P : Finset Place) (q : ℕ) : Set ↥P :=
  {v | Ideal.absNorm v.val.asIdeal ≤ q}

structure BatchData (P : Finset Place) {I : Type} [LinearOrder I]
    (S : I → Finset Groundˣ) (pairs : Finset (Ground × Ground))
    (X : Type) [Fintype X] (t : ℝ) (q C : ℕ) where
  big : primeP ≤ q
  growth : q ≤ C
  pt : 0 < t
  tol : t⁻¹ ≤ q
  dom : ∀ v : Place, Ideal.absNorm v.asIdeal ≤ C → v ∈ P
  old : Arc P
  oldSize : Bounded old q
  oldOff : ∀ v, v ∉ priorSet P q → old.RingAt v
  base : X → Arc P
  w : X → ℝ
  valid : IsLaw w
  size : ∀ l, Bounded (base l) q
  outside : ∀ l v, v ∉ priorSet P q → (base l).RingAt v
  d : ℕ
  dBig : primeP ≤ d
  dBound : scalarBound d ≤ q
  coeff : ∀ b ∈ pairs, RatFunc.C b.1 ∈ opSet omegaK d ∧ RatFunc.C b.2 ∈ opSet omegaK d
  depth : I → ℕ
  wide : ∀ i, primeP ≤ depth i
  bound : ∀ i, scalarBound (depth i) ≤ C
  short : ∀ i (a : ↥(S i)), RatFunc.C a.val.val ∈ opSet omegaK (depth i)
  count : ∀ i, (S i).card ≤ C
  arch : ∀ i (a : ↥(S i)) v, placeNorm (.inl v) (a.val.val - 1) ≤ ((q:ℝ)^6)⁻¹
  fin : ∀ i (a : ↥(S i)) (v : Place),
    (Ideal.absNorm v.asIdeal ≤ q ∨ ∃ j < i, Ideal.absNorm v.asIdeal ≤ scalarBound (depth j)) →
    placeNorm (.inr v) (a.val.val - 1) ≤ ((q:ℝ)^6)⁻¹

variable {P : Finset Place} {I X : Type} [Fintype X]
    {S : I → Finset Groundˣ} {pairs : Finset (Ground × Ground)} {t : ℝ} {q C d : ℕ}

theorem prior_mono (P : Finset Place) (le : q ≤ C) : priorSet P q ⊆ priorSet P C :=
  fun v h => (show Ideal.absNorm v.val.asIdeal ≤ q from h).trans le

theorem prior_card (P : Finset Place) (big : primeP ≤ q) :
    (Finset.univ.filter (fun v => v ∈ priorSet P q)).card ≤ E q :=
  active_count big _ (fun v h =>
    (show Ideal.absNorm v.val.asIdeal ≤ q from h).trans (ExplicitCurve.P.grows q))

theorem prior_regular (P : Finset Place) (big : primeP ≤ d) (bound : scalarBound d ≤ q)
    {x : Ground} (short : RatFunc.C x ∈ opSet omegaK d) :
    Integral (priorSet P q)ᶜ (diagRing P x) := by
  intro v hv
  change ‖placeMap (.inr v.val) x‖ ≤ 1
  rw [norm_placeMap]
  by_cases ne : x = 0
  · rw [ne,map_zero]
    exact zero_le_one
  by_contra! hi
  exact hv ((ground_support big short ne hi.ne').trans bound)

theorem diag_arch_diff (x : Ground) (v : InfinitePlace Ground) :
    ‖(diagRing P x).1 v - 1‖ = placeNorm (.inl v) (x-1) := by
  change ‖v.embedding x - 1‖ = _
  rw [← map_one v.embedding,← map_sub,InfinitePlace.norm_embedding_eq]
  rfl

theorem diag_finite_diff (x : Ground) (v : ↥P) :
    ‖(diagRing P x).2 v - 1‖ = placeNorm (.inr v.val) (x-1) := by
  change ‖placeMap (.inr v.val) x - 1‖ = _
  rw [← map_one (placeMap (.inr v.val)),← map_sub,norm_placeMap]

namespace BatchData
variable [LinearOrder I] (D : BatchData P S pairs X t q C)

theorem reserve_bound (i : I) (v : ↥P) (hv : v ∈ reserve P (S i)) :
    Ideal.absNorm v.val.asIdeal ≤ scalarBound (D.depth i) := by
  obtain ⟨a,ha⟩ := hv
  apply ground_support (D.wide i) (D.short i a) a.val.ne_zero
  exact fun h => ha ((norm_placeMap (.inr v.val) a.val.val).trans h)

include D in
theorem ordered_disjoint {i j : I} (lt : i < j) :
    Disjoint (reserve P (S i)) (reserve P (S j)) := by
  refine Set.disjoint_left.mpr ?_
  rintro v hv ⟨a,ha⟩
  have one : (1:ℝ) < q := by linarith only [budget_real D.big]
  have close := D.fin j a v.val (Or.inr ⟨i,lt,D.reserve_bound i v hv⟩)
  have le := (diag_finite_diff a.val.val v).trans_le close
  exact ha (unit_close (le.trans_lt (inv_lt_one_of_one_lt₀ (one_lt_pow₀ one (by decide)))))

include D in
theorem supports_disjoint : Pairwise (Function.onFun Disjoint (fun i => reserve P (S i))) := by
  intro i j ne
  rcases lt_or_gt_of_ne ne with h|h
  · exact D.ordered_disjoint h
  exact (D.ordered_disjoint h).symm

def build : Batch P S pairs X t q C where
  big := D.big
  growth := D.growth
  pt := D.pt
  tol := D.tol
  old := D.old
  prior := priorSet P q
  active := priorSet P C
  inc := prior_mono P D.growth
  nactive := prior_card P (D.big.trans D.growth)
  oldSize := D.oldSize
  oldOff := D.oldOff
  base := D.base
  w := D.w
  valid := D.valid
  size l := (D.size l).mono (Nat.cast_le.mpr D.growth)
  outside := D.outside
  integral b hb := by
    have dom : ∀ v : Place, Ideal.absNorm v.asIdeal ≤ scalarBound D.d → v ∈ P :=
      fun v hv => D.dom v ((hv.trans D.dBound).trans D.growth)
    exact ⟨integral_of_small D.dBig dom (D.coeff b hb).1,
           integral_of_small D.dBig dom (D.coeff b hb).2⟩
  coefficient b hb := by
    have cap : (scalarBound D.d : ℝ) ≤ C := Nat.cast_le.mpr (D.dBound.trans D.growth)
    exact ⟨(capped_of_small P D.dBig (D.coeff b hb).1).mono cap,
           (capped_of_small P D.dBig (D.coeff b hb).2).mono cap⟩
  regular b hb :=
    ⟨prior_regular P D.dBig D.dBound (D.coeff b hb).1,
     prior_regular P D.dBig D.dBound (D.coeff b hb).2⟩
  count := D.count
  scalar i a := (capped_of_small P (D.wide i) (D.short i a)).mono (Nat.cast_le.mpr (D.bound i))
  inverse i a :=
    (capped_inv_of_small P (D.wide i) (D.short i a)).mono (Nat.cast_le.mpr (D.bound i))
  support i a := supported_of_small_all (D.wide i)
    (fun v hv => D.dom v (hv.trans (D.bound i))) (D.short i a) a.val.ne_zero
  new i v hv := (D.reserve_bound i v hv).trans (D.bound i)
  disjoint := D.supports_disjoint
  arch i a v := (diag_arch_diff (P := P) a.val.val v).trans_le (D.arch i a v)
  fin i a v hv := (diag_finite_diff a.val.val v).trans_le (D.fin i a v.val (Or.inl hv))

#print axioms prior_regular
#print axioms supports_disjoint
#print axioms build
end BatchData
end ConcreteF.TriEnergy.Residual.FixedField
