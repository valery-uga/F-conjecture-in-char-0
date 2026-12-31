import CRTLatticeCommon

/-!
# Bounds at every place and relative approximation of coordinate scales

A single depth bound controls simultaneous integrality off the chosen
finite set and the sizes of both a principal idele and its inverse.
The number of eligible active primes is bounded independently of the
final set of places. At any individual coordinate the multipliers from
the ground field are dense, also with respect to relative error.
-/
open scoped Classical NumberField
open NumberField RationalSections ExplicitCurve
open RationalSections.Localization (placeMap norm_placeMap local_density)
noncomputable section
namespace ConcreteF.CRT.Lattice
set_option exponentiation.threshold 2048
set_option maxRecDepth 3900
set_option maxHeartbeats 1200000
attribute [local irreducible] ConcreteF.dimD ConcreteF.primeP

variable {P : Finset Place} {t : ℕ} {x : Ground}

theorem supported_of_small_all (ht : primeP ≤ t)
    (dom : ∀ v : Place, Ideal.absNorm v.asIdeal ≤ scalarBound t → v ∈ P)
    (small : RatFunc.C x ∈ opSet omegaK t) (ne : x ≠ 0) : Supported P x := by
  intro v out
  by_contra h
  exact out (dom v (ground_support ht small ne h))

theorem integral_of_small (ht : primeP ≤ t)
    (dom : ∀ v : Place, Ideal.absNorm v.asIdeal ≤ scalarBound t → v ∈ P)
    (small : RatFunc.C x ∈ opSet omegaK t) : IntegralAway P x := by
  by_cases ne : x = 0
  · intro v _
    rw [ne,map_zero]
    exact zero_le_one
  exact fun v out => (supported_of_small_all ht dom small ne v out).le

theorem capped_of_pair (P : Finset Place) (h : IntegralPair (coefficientBound t) x) :
    Capped (diagRing P x) (scalarBound t) := by
  constructor
  · intro v
    have av := h.arch v.embedding.toRatAlgHom
    rw [ground_dim] at av
    exact av
  intro v
  have fv := h.finite v.val
  rw [ground_dim] at fv
  exact (norm_placeMap (.inr v.val) x).trans_le fv

theorem capped_of_small (P : Finset Place) (ht : primeP ≤ t)
    (small : RatFunc.C x ∈ opSet omegaK t) :
    Capped (diagRing P x) (scalarBound t) := capped_of_pair P (ground_pair ht small)

theorem capped_inv_of_small (P : Finset Place) (ht : primeP ≤ t)
    (small : RatFunc.C x ∈ opSet omegaK t) :
    Capped (diagRing P x⁻¹) (scalarBound t) := by
  by_cases ne : x = 0
  · rw [ne,inv_zero,← ne]
    exact capped_of_small P ht small
  exact capped_of_pair P ((ground_pair ht small).inverse ne)

theorem principal_bounds (P : Finset Place) (ht : primeP ≤ t)
    (small : RatFunc.C x ∈ opSet omegaK t) (ne : x ≠ 0) :
    Capped (principal P ne).val (scalarBound t) ∧
    Capped ((principal P ne)⁻¹).val (scalarBound t) :=
  ⟨capped_of_small P ht small, capped_inv_of_small P ht small⟩

theorem active_count (ht : primeP ≤ t) (active : Set ↥P)
    (high : ∀ v ∈ active, Ideal.absNorm v.val.asIdeal ≤ ExplicitCurve.P t) :
    (Finset.univ.filter (fun v => v ∈ active)).card ≤ E t := by
  let s : Finset ↥P := Finset.univ.filter (fun v => v ∈ active)
  have sub : s.image Subtype.val ⊆ primeList Ground (ExplicitCurve.P t) := by
    intro v hv
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
    exact mem_primeList.mpr (high u (Finset.mem_filter.mp hu).2)
  rw [← Finset.card_image_of_injective s Subtype.val_injective]
  exact (Finset.card_le_card sub).trans (support_count_le_E ht le_rfl le_rfl)

theorem small_place_count (P : Finset Place) (ht : primeP ≤ t) :
    (Finset.univ.filter (fun v : ↥P => Ideal.absNorm v.val.asIdeal ≤ t)).card ≤ E t := by
  let A : Set ↥P := { v | Ideal.absNorm v.val.asIdeal ≤ t }
  have h : ∀ v ∈ A, Ideal.absNorm v.val.asIdeal ≤ ExplicitCurve.P t :=
    fun v hv => (show Ideal.absNorm v.val.asIdeal ≤ t from hv).trans (ExplicitCurve.P.grows t)
  simpa only [A,Set.mem_ofPred_eq] using active_count ht A h

private theorem relative {K : Type*} [NormedField K] (f : Ground →+* K)
    {s : K} (nz : s ≠ 0) {ε : ℝ} (he : 0 < ε)
    (approx : ∀ d : ℝ, 0 < d → ∃ a : Ground, ‖f a - s‖ < d) :
    ∃ a : Groundˣ, ‖f a.val / s - 1‖ ≤ ε := by
  have pos := norm_pos_iff.mpr nz
  obtain ⟨a,h⟩ := approx _ (lt_min (mul_pos he pos) pos)
  obtain ⟨close,small⟩ := lt_min_iff.mp h
  have ne : a ≠ 0 := by
    intro eq
    rw [eq,map_zero,zero_sub,norm_neg] at small
    exact (lt_irrefl _) small
  refine ⟨Units.mk0 a ne, ?_⟩
  change ‖f a / s - 1‖ ≤ ε
  have eq : f a / s - 1 = (f a - s)/s := by rw [sub_div,div_self nz]
  rw [eq,norm_div]
  exact (div_le_iff₀ pos).mpr close.le

theorem approx_complex (v : InfinitePlace Ground) {s : ℂ} (nz : s ≠ 0)
    {ε : ℝ} (he : 0 < ε) : ∃ a : Groundˣ, ‖v.embedding a.val / s - 1‖ ≤ ε := by
  refine relative v.embedding nz he ?_
  intro d hd
  let c : ℕ := primeP + ⌈‖s‖⌉₊ + ⌈d⁻¹⌉₊
  have hc : primeP ≤ c := by unfold c; omega
  have size : ‖s‖ ≤ (c:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (by unfold c; omega))
  have inv : d⁻¹ ≤ (c:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (by unfold c; omega))
  have close := inv_anti₀ (inv_pos.mpr hd) inv
  rw [inv_inv] at close
  obtain ⟨a,_,ha⟩ := complex_net hc v s size
  exact ⟨a,ha.trans_le close⟩

theorem approx_finite (v : Place) {s : Local v} (nz : s ≠ 0)
    {ε : ℝ} (he : 0 < ε) :
    ∃ a : Groundˣ, ‖placeMap (.inr v) a.val / s - 1‖ ≤ ε := by
  refine relative (placeMap (.inr v)) nz he ?_
  intro d hd
  obtain ⟨a,h⟩ := (local_density (.inr v)).exists_dist_lt s hd
  rw [dist_comm,dist_eq_norm] at h
  exact ⟨a,h⟩

#print axioms supported_of_small_all
#print axioms integral_of_small
#print axioms principal_bounds
#print axioms active_count
#print axioms small_place_count
#print axioms approx_complex
#print axioms approx_finite
end ConcreteF.CRT.Lattice
