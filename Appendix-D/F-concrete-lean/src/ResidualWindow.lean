import ResidualWords
import CRTLatticeSchedule
import SpectralGenerate
import FRMomEnergyTree

/-!
# The full finite windows at a node

The window includes every infinite place and the finite primes of
norm at most x. The inverse sixth-power tolerance is divided by ten
for the requested tests. Every new subwindow refines the old one.
-/
open scoped Classical NumberField
open NumberField RationalSections ExplicitCurve MeasureTheory
open RationalSections.Localization (placeNorm AllPlaces)
open ConcreteF.CRT ConcreteF.CRT.Lattice
open ConcreteF.Final ConcreteF.TriEnergy.Tree ConcreteF.TriEnergy.Signed
open ConcreteF.TriEnergy.Spectral
noncomputable section
namespace ConcreteF.TriEnergy.Residual.FixedField
set_option exponentiation.threshold 2048
set_option maxRecDepth 4500
set_option maxHeartbeats 750000
attribute [local irreducible] ConcreteF.dimD ConcreteF.primeP

def sites (x : ℕ) : Places :=
  Finset.univ.image Sum.inl ∪ (primeList Ground x).image Sum.inr

def width (x : ℕ) := ((x:ℝ)^6)⁻¹/10

def precision (x : ℕ) := 480*x^6

def extra (x d : ℕ) := allMul (sites x) (width x) d

variable {x y d e : ℕ}

theorem sites_arch (x : ℕ) (v : InfinitePlace Ground) : Sum.inl v ∈ sites x :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))

theorem sites_fin (x : ℕ) (v : Place) : Sum.inr v ∈ sites x ↔ Ideal.absNorm v.asIdeal ≤ x := by
  simp [sites,mem_primeList]

instance sites_nonempty (x : ℕ) : Nonempty ↥(sites x) :=
  ⟨⟨_,sites_arch x (InfinitePlace.mk (IsAlgClosed.lift : Ground →ₐ[ℚ] ℂ).toRingHom)⟩⟩

theorem sites_mono (le : x ≤ y) : sites x ⊆ sites y := by
  rintro (v|v) h
  · exact sites_arch _ _
  exact (sites_fin _ _).mpr (((sites_fin _ _).mp h).trans le)

theorem sites_card (big : primeP ≤ x) : (sites x).card ≤ E x := by
  have high := budget100 big
  have lo := primeP_prime.two_le.trans big
  have arch : Fintype.card (InfinitePlace Ground) ≤ x := by exact_mod_cast arch_count_le big
  have prod := (Within.start lo (Nat.le_refl x)).factorial.pow (dimWithin big)
  have fin := primeList_card Ground x
  rw [ground_dim] at fin
  refine (Finset.card_union_le _ _).trans ((Nat.add_le_add
    (Finset.card_image_le.trans Finset.card_univ.le) (Finset.card_image_le.trans fin)).trans ?_)
  exact ((Within.start lo arch).add prod).pay (by omega)

theorem precision_lower (big : primeP ≤ x) : 100 ≤ precision x := by
  have one : 1 ≤ x := primeP_prime.pos.trans_le big
  exact (by norm_num : 100 ≤ 480*1).trans (Nat.mul_le_mul_left _ (one_le_pow₀ one))

theorem precision_upper (big : primeP ≤ x) : precision x ≤ E x := by
  have high : 480 ≤ x :=
    (show 480 ≤ 2^816 by decide +kernel).trans (primeP_large.le.trans big)
  have lo := primeP_prime.two_le.trans big
  exact ((Within.start lo high).mul ((Within.start lo (Nat.le_refl _)).pow
    (Within.start lo (show 6 ≤ x by omega)))).pay (by omega)

theorem width_pos (big : primeP ≤ x) : 0 < width x := by
  have h := budget_pos big
  unfold width
  positivity

theorem width_small (big : primeP ≤ x) : width x < 1/10 := by
  have h : (1:ℝ) < x := by linarith only [budget_real big]
  exact div_lt_div_of_pos_right (inv_lt_one_of_one_lt₀
    (one_lt_pow₀ h (show 6 ≠ 0 by decide))) (by norm_num)

theorem width_mono (big : primeP ≤ x) (le : x ≤ y) : width y ≤ width x :=
  div_le_div_of_nonneg_right (request_precision big le) (by norm_num)

theorem width_eq (x : ℕ) : 48*(precision x:ℝ)⁻¹ = width x := by
  rw [precision,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_inv,width]
  ring

theorem placeInput (big : primeP ≤ x) (le : x+1 ≤ d) :
    PlaceInput (sites x) d (precision x) :=
  ⟨big.trans ((Nat.le_succ _).trans le),precision_lower big,fun v h =>
    (Nat.add_le_add_right ((sites_fin x v).mp h) 1).trans le⟩

theorem mem_extra {a : Groundˣ} : a ∈ extra x d ↔
    Budget omegaK d a ∧ window (sites x) (width x) (a.val-1) := by
  rw [extra,allMul,Finset.mem_filter,mem_generators]

theorem extra_mono (le : d ≤ e) : extra x d ⊆ extra x e := by
  intro a h
  obtain ⟨small,win⟩ := mem_extra.mp h
  exact mem_extra.mpr ⟨small.mono le,win⟩

theorem contains_tests {J : Type} {o : Offer Groundˣ J} (incl : extra x d ⊆ o.tests) :
    testsAt o (sites x) d (precision x:ℝ)⁻¹ := by
  intro a h win
  refine incl (mem_extra.mpr ⟨h,fun v hv => ?_⟩)
  rw [← width_eq]
  exact win ⟨v,hv⟩

#print axioms sites_card
#print axioms contains_tests
end ConcreteF.TriEnergy.Residual.FixedField
