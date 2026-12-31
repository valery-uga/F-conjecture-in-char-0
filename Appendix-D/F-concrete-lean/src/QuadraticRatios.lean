import QuadraticOff

/-!
# Ratios of admissible base motions avoid both signs

Choose all the parameters in a window of width less than 1/10.
At a single infinite place this excludes two opposite parameters.
-/
open scoped Classical NumberField
open NumberField
open RationalSections.Localization (placeNorm)
open ExplicitCurve (E P)
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.TriEnergy.Signed
open ConcreteF.TriEnergy.Residual.FixedField (sites width width_small sites_arch)
noncomputable section
namespace ConcreteF.Quadratic
set_option maxHeartbeats 675000
set_option maxRecDepth 3600
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

variable {t d N : ℕ} {r s : Groundˣ}

theorem signs (big : primeP ≤ t) (mr : r ∈ allMul (sites t) (width t) d)
    (ms : s ∈ allMul (sites t) (width t) d) : r.val ≠ -s.val := by
  let v := NumberField.InfinitePlace.mk (IsAlgClosed.lift : Ground →ₐ[ℚ] ℂ).toRingHom
  have a := (JointWindow.atMul.mp mr).2 _ (sites_arch t v)
  have b := (JointWindow.atMul.mp ms).2 _ (sites_arch t v)
  have e := ((placeNorm (.inl v)).add_le (r.val-1) (s.val-1)).trans (add_le_add a b)
  intro eq
  rw [eq,show -s.val-1+(s.val-1) = -(2:Ground) by ring,map_neg_eq_map] at e
  have two : placeNorm (.inl v) (2:Ground) = 2 := by
    change v (2:Ground) = 2
    rw [← NumberField.InfinitePlace.norm_embedding_eq,map_ofNat]
    norm_num
  rw [two] at e
  linarith only [e,width_small big]

theorem ratio_ne (big : primeP ≤ t) (mr : r ∈ allMul (sites t) (width t) d)
    (ms : s ∈ allMul (sites t) (width t) d) (ne : r ≠ s) :
    (r*s⁻¹).val^2 ≠ 1 := by
  intro h
  rw [Units.val_mul,Units.val_inv_eq_inv_val,← div_eq_mul_inv,div_pow,
    div_eq_iff (pow_ne_zero _ s.ne_zero),one_mul] at h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with a|b
  · exact ne (Units.ext a)
  exact signs big mr ms b

theorem product (m c : Ground) (r s : Groundˣ) :
    rowOp m c r * (rowOp m c s)⁻¹ = rowOp m c (r*s⁻¹) := by
  rw [rowOp_mul,rowOp_inv]

theorem samples (big : primeP ≤ t) (few : N ≤ P t) :
    ∃ a : Fin N → Groundˣ, (∀ i, a i ∈ allMul (sites t) (width t) (E t+1)) ∧
    ∀ i j, i ≠ j → (a i * (a j)⁻¹).val^2 ≠ 1 ∧
      RatFunc.C (a i * (a j)⁻¹).val ∈ opSet omegaK (E t+3) := by
  obtain ⟨a,inj,m⟩ := Child.samples_mul big (Child.samples_cap t) (Child.samples_width big) few
  exact ⟨a,m,fun i j ne => ⟨ratio_ne big (m i) (m j) (inj.ne ne),
    ChildSide.ratio_mem (JointWindow.atMul.mp (m i)).1 (JointWindow.atMul.mp (m j)).1⟩⟩

#print axioms samples
end ConcreteF.Quadratic
