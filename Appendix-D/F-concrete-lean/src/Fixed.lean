import Family
import MarksClear
import RankGeometry

/-!
# Specialization to equation (1.1)

The fixed input uses ConcreteF.radius, with its literal defining equation
radius_exact. No selection based on a cone test occurs in these definitions.
Theorems with an extra numerical premise identify that premise in their type.
-/
open scoped Classical
open CategoryTheory AlgebraicGeometry Filter
open RationalSections RationalSections.Configuration RationalSections.LabelHeight
open ZeroMain
noncomputable section
namespace ConcreteF

universe u
variable {L : Type u} [Field L]

def namedMarks : ↥fixedLabels ≃ Labels :=
  markEquiv primeP_prime primeP_large omegaK_primitive radius

theorem namedMarks_apply (i : ↥fixedLabels) : mark omegaK dimD radius (namedMarks i) = i.val :=
  mark_equiv_apply primeP_prime primeP_large omegaK_primitive radius i

theorem fixed_height : height fixedLabels = radius :=
  powerBox_height omegaK (positive_dim primeP_prime) size_at_least_one

theorem fixed_height_tests (T : PsiIndex ↥fixedLabels) :
    Bounds.computed fixedLabels T = height (T.val.image Subtype.val) :=
  powerBox_computed omegaK dimD radius T

theorem fixed_minor_test :
    0 < minorTotal fixedLabels ↔ (Bounds.winners radius (Bounds.computed fixedLabels)).Nonempty :=
  (minor_pos_iff fixedLabels).trans (powerBox_exact omegaK dimD size_at_least_one).symm

def D (M : Space L Labels) (G : M.StandardFacts) : M.classes.N₁ →ₗ[ℝ] ℝ :=
  G.divisor namedMarks (minorCoeffs fixedLabels)

def D₁ (M : Space L Labels) (G : M.StandardFacts) : M.classes.N₁ →ₗ[ℝ] ℝ :=
  ((((minorTotal fixedLabels : ℤ) : ℚ)⁻¹ : ℚ) : ℝ) • D M G

theorem fixed_F_nef (M : Space L Labels) (G : M.StandardFacts)
    (c : RootedPartition Labels) :
    0 ≤ D M G (M.classes.F c) :=
  minor_f_nef fixedLabels namedMarks G c

theorem fixed_F_nef_normalized (M : Space L Labels) (G : M.StandardFacts)
    (c : RootedPartition Labels) :
    0 ≤ D₁ M G (M.classes.F c) := by
  rw [D₁, LinearMap.smul_apply, smul_eq_mul, Rat.cast_inv, Rat.cast_intCast]
  exact mul_nonneg (inv_nonneg.mpr (Int.cast_nonneg (minorTotal_nonneg _)))
    (fixed_F_nef M G c)

section
variable [IsAlgClosed L] [CharZero L] {ξ : L}
    (hξ : IsPrimitiveRoot ξ (3*primeP)) (M : Space L Labels) (G : M.StandardFacts)

omit [IsAlgClosed L] in
include hξ in
theorem fixed_identify :
    ∃ σ : Ground →+* L, σ omegaK = ξ ∧
      (fun a => mapRatFunc σ (mark omegaK dimD radius a)) = mark ξ dimD radius := by
  obtain ⟨σ,e,_⟩ := embedding_at_root (Nat.mul_pos (by decide) primeP_prime.pos)
    omegaK_primitive hξ
  refine ⟨σ.toRingHom,e,funext fun a => ?_⟩
  exact (map_mark σ.toRingHom _ _ _ _).trans (by rw [show σ.toRingHom omegaK = ξ from e])

include hξ in
theorem fixed_degree (f : M.Curve) (hf : M.Realizes (mark ξ dimD radius) f) :
    D M G (M.cycle f) = -(minorTotal fixedLabels : ℝ) := by
  obtain ⟨σ,_,eq⟩ := fixed_identify hξ
  rw [← eq] at hf
  exact minor_value fixedLabels namedMarks σ _ namedMarks_apply G hf

include hξ in
theorem fixed_degree_nonpositive (f : M.Curve) (hf : M.Realizes (mark ξ dimD radius) f) :
    D M G (M.cycle f) ≤ 0 :=
  (fixed_degree hξ M G f hf).trans_le (neg_nonpos.mpr (Int.cast_nonneg (minorTotal_nonneg _)))

include hξ in
theorem fixed_negative_iff (f : M.Curve) (hf : M.Realizes (mark ξ dimD radius) f) :
    D M G (M.cycle f) < 0 ↔ ¬decomposed fixedLabels := by
  rw [fixed_degree hξ M G f hf, neg_neg_iff_pos, Int.cast_pos, minor_pos_iff]

include hξ in
/-- Assemble the claim when the finite numerical obstruction has been proved. -/
theorem fixed_from_obstruction (bad : ¬decomposed fixedLabels) :
    (∃! f : M.Curve, M.Realizes (mark ξ dimD radius) f) ∧
    ∀ f : M.Curve, M.Realizes (mark ξ dimD radius) f →
      IsClosedImmersion f.val ∧
      (∀ c, 0 ≤ D M G (M.classes.F c)) ∧
      D M G (M.cycle f) < 0 ∧
      (∀ c, 0 ≤ D₁ M G (M.classes.F c)) ∧
      D₁ M G (M.cycle f) = -1 ∧ M.cycle f ∉ M.classes.FCone := by
  obtain ⟨_,unique,imm⟩ := fixed_family hξ M G
  refine ⟨unique,fun f hf => ?_⟩
  obtain ⟨_,_,closed⟩ := imm f hf
  have neg := (fixed_negative_iff hξ M G f hf).2 bad
  obtain ⟨σ,_,eq⟩ := fixed_identify hξ
  rw [← eq] at hf
  obtain ⟨_, pos, _, positive, value, outside⟩ :=
    minor_geometry fixedLabels bad namedMarks σ _ namedMarks_apply G hf
  exact ⟨closed,pos,neg,positive,value,outside⟩
end

/-- An independent sufficient input for the finite numerical obstruction.
The finite rational test list can be much smaller than the polynomial box. -/
theorem fixed_from_packing {s : Finset (RatFunc Ground)}
    (budget : packingRadius (powerBasisFor primeP_prime omegaK_primitive) s ≤ radius)
    (bad : ¬decomposed s) : ¬decomposed fixedLabels :=
  packed_cyclotomic primeP_prime primeP_large omegaK_primitive budget bad

#print axioms fixed_height
#print axioms fixed_height_tests
#print axioms fixed_minor_test
#print axioms fixed_F_nef
#print axioms fixed_F_nef_normalized
#print axioms fixed_degree
#print axioms fixed_degree_nonpositive
#print axioms fixed_negative_iff
#print axioms fixed_from_obstruction
#print axioms fixed_from_packing

end ConcreteF
