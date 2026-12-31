import ResidualExperiment
import CRTLatticeBounds

/-!
# Target boxes and quantitative relative error

For a target of size and inverse size at most B we use a common
radius B⁻⁴ at the specified places. All other finite coordinates are
integral rings. The lattice scale has a smaller absolute error, giving
a relative error at most 1/(3n) before replacing the local scales by
field elements.
-/
open scoped Classical NumberField
open NumberField RationalSections ExplicitCurve MeasureTheory
open RationalSections.Localization (placeMap AllPlaces placeNorm)
open ConcreteF.CRT ConcreteF.CRT.Lattice
open ConcreteF.TriEnergy.Residual.Reservation (Bounded)
open ConcreteF.Final ConcreteF.TriEnergy.Tree
noncomputable section
namespace ConcreteF.TriEnergy.Residual.FixedField
set_option exponentiation.threshold 2048
set_option maxRecDepth 4700
set_option maxHeartbeats 1700000
attribute [local irreducible] ConcreteF.dimD ConcreteF.primeP

variable {P : Finset Place} {S : Finset (AllPlaces Ground)} {X : Type} {B C n d : ℕ}

def extendAim (f : ↥S → X → Groundˣ) (v : AllPlaces Ground) (x : X) : Groundˣ :=
  if h : v ∈ S then f ⟨v,h⟩ x else 1

def targetArc (P : Finset Place) (f : ↥S → X → Groundˣ) (hB : primeP ≤ B)
    (x : X) : Arc P where
  c v := v.embedding (extendAim f (.inl v) x).val
  R _ := ((B:ℝ)^4)⁻¹
  d v := placeMap (.inr v.val) (extendAim f (.inr v.val) x).val
  S v := if Sum.inr v.val ∈ S then ((B:ℝ)^4)⁻¹ else 1
  hR _ := inv_pos.mpr (pow_pos (budget_pos hB) _)
  hS _ := by split; exact inv_pos.mpr (pow_pos (budget_pos hB) _); exact one_pos

theorem target_off (f : ↥S → X → Groundˣ) (hB : primeP ≤ B)
    (x : X) (v : ↥P) (off : Sum.inr v.val ∉ S) : (targetArc P f hB x).RingAt v := by
  constructor <;> simp [targetArc,extendAim,off]

theorem target_active (f : ↥S → X → Groundˣ) (hB : primeP ≤ B)
    (x : X) (v : ↥P) (on : Sum.inr v.val ∈ S) : ¬ (targetArc P f hB x).RingAt v := by
  intro ring
  have one : (1:ℝ) < B := by linarith only [budget_real hB]
  have small := inv_lt_one_of_one_lt₀ (one_lt_pow₀ one (show 4 ≠ 0 by decide))
  exact small.ne (by simpa only [targetArc,if_pos on] using ring.2)

structure AimBound (f : ↥S → X → Groundˣ) (B : ℕ) : Prop where
  big : primeP ≤ B
  direct : ∀ v x, placeNorm v.val (f v x).val ≤ B
  inverse : ∀ v x, placeNorm v.val ((f v x).val)⁻¹ ≤ B

theorem aim_of_depth {f : ↥S → X → Groundˣ}
    (hd : primeP ≤ d) (hB : primeP ≤ B) (cast : scalarBound d ≤ B)
    (small : ∀ v x, RatFunc.C (f v x).val ∈ opSet omegaK d) : AimBound f B := by
  have bound (v : ↥S) (x : X) := ground_pair hd (small v x)
  have boundAt {a : Ground} (ha : IntegralPair (coefficientBound d) a)
      (v : AllPlaces Ground) : placeNorm v a ≤ B := by
    refine le_trans ?_ (Nat.cast_le.mpr cast)
    cases v with
    | inl v =>
      have cap := (capped_of_pair ∅ ha).1 v
      change ‖v.embedding a‖ ≤ _ at cap
      rw [InfinitePlace.norm_embedding_eq] at cap
      exact cap
    | inr v =>
      have cap := ha.finite v
      rw [ground_dim] at cap
      exact cap
  exact ⟨hB,fun v x => boundAt (bound v x) v.val,
    fun v x => boundAt ((bound v x).inverse (f v x).ne_zero) v.val⟩

theorem target_bounded {f : ↥S → X → Groundˣ} (h : AimBound f B) (x : X) :
    Bounded (targetArc P f h.big x) (B^4 : ℕ) := by
  have one : (1:ℝ) ≤ B := by linarith only [budget_real h.big]
  have power : (B:ℝ) ≤ (B:ℝ)^4 := le_self_pow₀ one (by decide)
  have high := one.trans power
  have low := inv_le_one_of_one_le₀ high
  have direct (v : AllPlaces Ground) : placeNorm v (extendAim f v x).val ≤ (B:ℝ)^4 := by
    unfold extendAim
    split
    next hv => exact (h.direct ⟨v,hv⟩ x).trans power
    next _ => simpa using high
  rw [Nat.cast_pow]
  refine ⟨?_,fun v => low.trans high,fun v => (inv_inv _).le,?_,?_,?_⟩
  · intro v
    change ‖v.embedding _‖ ≤ _
    rw [InfinitePlace.norm_embedding_eq]
    exact direct (.inl v)
  · intro v
    exact (Localization.norm_placeMap (.inr v.val) _).trans_le (direct (.inr v.val))
  · intro v
    by_cases hv : Sum.inr v.val ∈ S
    · simpa only [targetArc,if_pos hv] using low.trans high
    simpa only [targetArc,if_neg hv] using high
  intro v
  by_cases hv : Sum.inr v.val ∈ S
  · simp [targetArc,hv]
  simpa only [targetArc,if_neg hv,inv_one] using high

theorem relative_price (hB : primeP ≤ B) (step : B ≤ C) (hn : 0 < n) (size : n ≤ B) :
    (((C:ℝ)^5)⁻¹ + ((B:ℝ)^4)⁻¹)*(B:ℝ) ≤ (n:ℝ)⁻¹/3 := by
  have big := budget_real hB
  have pos := budget_pos hB
  have one : 1 ≤ (B:ℝ) := by linarith only [big]
  have le := (pow_le_pow_right₀ one (show 4 ≤ 5 by decide)).trans
    (pow_le_pow_left₀ pos.le (Nat.cast_le.mpr step) 5)
  have div : (B:ℝ)⁻¹ ≤ (n:ℝ)⁻¹ := inv_anti₀ (Nat.cast_pos.mpr hn) (Nat.cast_le.mpr size)
  refine (mul_le_mul_of_nonneg_right
    (add_le_add_left (inv_anti₀ (pow_pos pos _) le) _) pos.le).trans ?_
  refine le_trans ?_ (div_le_div_of_nonneg_right div (by norm_num : (0:ℝ) ≤ 3))
  field_simp
  nlinarith only [big]

theorem relative_error {F : Type} [NormedField F] {x y z : F}
    (hB : primeP ≤ B) (step : B ≤ C) (hn : 0 < n) (size : n ≤ B)
    (nz : y ≠ 0) (large : ‖y⁻¹‖ ≤ B)
    (err : ‖x-z‖ ≤ ((C:ℝ)^5)⁻¹) (near : ‖x-y‖ ≤ ((B:ℝ)^4)⁻¹) :
    ‖z/y-1‖ ≤ (n:ℝ)⁻¹/3 := by
  rw [div_sub_one nz,div_eq_mul_inv,norm_mul]
  refine le_trans ?_ (relative_price hB step hn size)
  rw [norm_sub_rev] at err
  exact mul_le_mul ((norm_sub_le_norm_sub_add_norm_sub z x y).trans (add_le_add err near))
    large (norm_nonneg _) (by positivity)

#print axioms aim_of_depth
#print axioms target_bounded
#print axioms relative_error
end ConcreteF.TriEnergy.Residual.FixedField
