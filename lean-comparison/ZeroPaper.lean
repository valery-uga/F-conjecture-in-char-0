import FullProof

/- Section 3.8 of f-conjecture-zero.tex.
   Color 0 names the root. The three active colors are 1, 2 and 3.
   The statement of the height condition uses only Mathlib notions. -/

open Set MeasureTheory
open scoped Classical Polynomial ENNReal
noncomputable section
namespace ZeroPaper

abbrev Omega (k : Type*) [Field k] :=
  {χ : RatFunc k → Fin 4 //
    (∃ a, χ a = 1) ∧ (∃ b, χ b = 2) ∧ (∃ c, χ c = 3)}

variable {k : Type*} [Field k]

/-- The event R_T in §3.4. In particular, color 0 cannot occur in T. -/
def R (T : Finset (RatFunc k)) : Set (Omega k) :=
  {χ | χ.val '' (T : Set (RatFunc k)) = ({1,2,3} : Set (Fin 4))}

/-- Only the height equality in (F2) on sets of size at least 3.
    D lists all ordered differences after clearing one denominator g.
    The expression on the right removes the degree of the common factor. -/
def F2 (ν : Measure (Omega k)) : Prop :=
  ∀ T : Finset (RatFunc k), 3 ≤ T.card →
    ∃ (g : k[X]) (D : (↥T × ↥T) → k[X]), g ≠ 0 ∧
      (∀ ij, algebraMap k[X] (RatFunc k) (D ij) =
        algebraMap k[X] (RatFunc k) g * (ij.1.val - ij.2.val)) ∧
      ν (R T) =
        ((Finset.univ.sup (fun ij => (D ij).natDegree) -
          (Finset.univ.gcd D).natDegree : ℕ) : ℝ≥0∞)

/-- The generating transformations of §3.2 and the name changes of §3.3.
    We write a label change in forward form, (g χ)(φ x) = χ(x). -/
def generator (g : Omega k → Omega k) : Prop :=
  (∃ u v : RatFunc k, u ≠ 0 ∧ ∀ χ x, (g χ).val (u*x+v) = χ.val x) ∨
  (∃ (a b : k) (φ : RatFunc k ≃ₐ[k] RatFunc k),
    a ≠ 0 ∧ φ RatFunc.X = RatFunc.C a * RatFunc.X + RatFunc.C b ∧
    ∀ χ x, (g χ).val (φ x) = χ.val x) ∨
  (∃ σ : Equiv.Perm (Fin 4), σ 0 = 0 ∧ ∀ χ x, (g χ).val x = σ (χ.val x))

/-- The part of (F1) used by the proof. -/
def F1 (ν : Measure (Omega k)) : Prop :=
  SigmaFinite ν ∧ ∀ g : Omega k → Omega k, generator g → MeasurePreserving g ν ν

open RationalSections RationalSections.LabelHeight RationalSections.Compactness

/-- Every choice of a clearing denominator gives precisely the height
    used in the verified numerical argument. -/
theorem cleared_height (T : Finset (RatFunc k)) (ht : 2 ≤ T.card)
    (g : k[X]) (D : (↥T × ↥T) → k[X]) (ng : g ≠ 0)
    (e : ∀ ij, liftP k (D ij) = liftP k g * (ij.1.val - ij.2.val)) :
    Finset.univ.sup (fun ij => (D ij).natDegree) -
      (Finset.univ.gcd D).natDegree = height T := by
  obtain ⟨a,P,h⟩ := height_primitive T ht
  obtain ⟨q,hq,eq⟩ := primitive_factor h (b := liftP k g) (S := D) e
  have nq : q ≠ 0 := by
    intro z
    have n : liftP k g ≠ 0 := RatFunc.algebraMap_ne_zero ng
    exact div_ne_zero n h.nz (by rw [← hq,z,map_zero])
  obtain ⟨B,bez⟩ := primitive_bezout h
  rw [← Configuration.degree_from_bezout D (height T) nq eq bez h.bound h.top,
    Nat.add_sub_cancel]

/-- Both versions of the coloring space consist of exactly the same
    functions with all three active colors present. -/
def toSpace (χ : Omega k) : Space (RatFunc k) := ⟨χ.val,proper_seen χ⟩

theorem correct_of_F2 [Countable k] {ν : Measure (Omega k)} (h : F2 ν) :
    Correct (ν.map toSpace) := by
  have _ : Countable (RatFunc k) := countable_rat
  have m : Measurable (toSpace (k := k)) := by
    unfold toSpace
    exact measurable_subtype_coe.subtype_mk
  intro T
  rw [Measure.map_apply m (anchor_open T).measurableSet]
  have he : toSpace ⁻¹' (anchor T : Set _) = R T := by
    ext χ
    exact seen_image T χ.val
  rw [he]
  by_cases ht : 3 ≤ T.card
  · obtain ⟨g,D,n,e,r⟩ := h T ht
    rw [r,cleared_height T (by omega) g D n e,H,ENNReal.ofReal_natCast]
  have no : R T = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun χ hx => ?_
    exact small_unseen χ.val (lt_of_not_ge ht) ((seen_image T _).mpr hx)
  rw [no,measure_empty,empty_height (lt_of_not_ge ht),ENNReal.ofReal_zero]

/-- Finite distributions of the individual color patterns supply
    nonnegative weights satisfying every finite height equation. -/
theorem decompose_of_F2 [Countable k] {ν : Measure (Omega k)} (h : F2 ν)
    (s : Finset (RatFunc k)) : decomposed s := by
  let μ := ν.map toSpace
  let l : ↥s → RatFunc k := Subtype.val
  let e := (Fintype.equivFin (Swatch ↥s)).symm
  refine ⟨_,fun j => weight μ l (e j),fun j => block (e j),
    fun _ => measureReal_nonneg,?_⟩
  intro t _
  exact (e.sum_comp (fun c => weight μ l c * Rooted.observed (block c) t)).trans
    (heights l (correct_of_F2 h) t)

/-- The implication needed after §3.8, for every prime in Theorem 1.1.
    No invariance, sigma finiteness, line rule or local theorem is a
    hypothesis. The proof goes through the checked finite obstruction. -/
theorem no_F2 {p : ℕ} (hp : p.Prime) (large : 2^816 < p) :
    ¬ ∃ ν : Measure (Omega (CyclotomicField (3*p) ℚ)), F2 ν := by
  rintro ⟨ν,h⟩
  have _ : Countable (OneField.field p) := OneField.countable
  obtain ⟨s,bad,_⟩ := Localization.numerical_obstruction hp large.le
  exact bad s (Finset.Subset.refl _) (decompose_of_F2 h s)

def fromSpace (c : Space (RatFunc k)) : Omega k :=
  ⟨c.val, c.property.elim fun _ h => seen_proper h⟩

/-- An explicit measurable equivalence. Both directions leave all colors
    unchanged. The inverse uses the three witnesses on a finite set. -/
def colorEquiv : Omega k ≃ᵐ Space (RatFunc k) where
  toFun := toSpace
  invFun := fromSpace
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  measurable_toFun := by unfold toSpace; exact measurable_subtype_coe.subtype_mk
  measurable_invFun := by unfold fromSpace; exact measurable_subtype_coe.subtype_mk

theorem borel_coloring_space [Countable k] : BorelSpace (Omega k) := by
  have _ : Countable (RatFunc k) := countable_rat
  infer_instance

/-- Check the actions on individual labels, including the direction of
    the inverse, directly against the formulas of §3. -/
theorem generator_match (e : Space (RatFunc k) ≃ₜ Space (RatFunc k))
    (he : e ∈ Compactness.named (symmetries k)) :
    generator (colorEquiv.symm ∘ e ∘ colorEquiv) := by
  have color (σ : Paint) :
      generator (colorEquiv.symm ∘ paint (L := RatFunc k) σ ∘ colorEquiv) :=
    Or.inr (Or.inr ⟨σ.val,σ.property,fun _ _ => rfl⟩)
  have base (a : kˣ) (b : k) :
      generator (colorEquiv.symm ∘ change a b ∘ colorEquiv) :=
    Or.inr (Or.inl ⟨a.val,b,LabelHeight.sub a b,a.ne_zero,sub_var a b,
      fun χ x => rename_at (LabelHeight.sub a b).toEquiv (toSpace χ) x⟩)
  rcases he with ((h|⟨b,rfl⟩)|⟨_,rfl⟩)
  · rcases h with (((⟨v,rfl⟩|⟨u,rfl⟩)|⟨b,rfl⟩)|⟨a,rfl⟩)
    · refine Or.inl ⟨1,v,one_ne_zero,fun χ x => ?_⟩
      rw [one_mul]
      exact rename_at (Equiv.addRight v) (toSpace χ) x
    · refine Or.inl ⟨u.val,0,u.ne_zero,fun χ x => ?_⟩
      rw [add_zero]
      exact rename_at (Equiv.mulLeft₀ u.val u.ne_zero) (toSpace χ) x
    · exact base 1 b
    · exact base a 0
  · exact color (rot b)
  · exact color flip

/-- This route uses the very measure from §3.8, without constructing
    another invariant measure by compactness. -/
def givenMeasure [Countable k] {ν : Measure (Omega k)} (h₁ : F1 ν) (h₂ : F2 ν) :
    LabelHeight.Universe k where
  μ := ν.map colorEquiv
  finite := by
    have _ : SigmaFinite ν := h₁.1
    exact colorEquiv.sigmaFinite_map
  correct := correct_of_F2 h₂
  preserve := by
    have _ : Countable (RatFunc k) := countable_rat
    intro e he
    have a := h₁.2 _ (generator_match e he)
    have m := e.continuous.measurable
    refine ⟨m,?_⟩
    have eq : (colorEquiv (k := k)) ∘ (colorEquiv.symm ∘ e ∘ colorEquiv) = e ∘ colorEquiv := by
      funext x
      exact colorEquiv.apply_symm_apply _
    rw [Measure.map_map m colorEquiv.measurable,← eq,
      ← Measure.map_map colorEquiv.measurable a.measurable,a.map_eq]

/-- Direct contradiction from §3.8. The arithmetic and measure arguments
    are those of VerifiedGap. No finite decomposition is assumed. -/
theorem no_F1_F2 {p : ℕ} (hp : p.Prime) (large : 2^816 < p) :
    ¬ ∃ ν : Measure (Omega (CyclotomicField (3*p) ℚ)), F1 ν ∧ F2 ν := by
  rintro ⟨ν,h₁,h₂⟩
  have _ : Countable (OneField.field p) := OneField.countable
  exact (Localization.verified_cyclotomic hp large.le).false (givenMeasure h₁ h₂)

section Local

open Localization
attribute [local instance] groundNorm field_countable
variable {F : Type*} [Field F] [NumberField F] {ν : Measure (Omega F)}

/-- Proposition 6.2, before the final contradiction. The repeated-color
    and finite-class arguments apply on one common conull set for P. -/
theorem proposition_6_2 (h₁ : F1 ν) (h₂ : F2 ν) (P : Blocks.Placement F) :
    ∀ᵐ χ ∂ν, toSpace χ ∈ Blocks.odd P →
      ∀ c : Fin 4, c ≠ 0 →
        {x : RatFunc F | (∃ a b : F, x = RatFunc.C a * RatFunc.X + RatFunc.C b) ∧
          χ.val x = c}.Infinite := by
  let U := givenMeasure h₁ h₂
  have m : MeasurePreserving toSpace ν U.μ :=
    ⟨colorEquiv.measurable,rfl⟩
  have repeated := non_singleton grid_szemeredi U P
  filter_upwards [m.quasiMeasurePreserving.ae (pencil_ae U),
    m.quasiMeasurePreserving.ae repeated] with χ pencil r odd c nc
  have rep : Rows.repeated (toSpace χ) := r odd
  have tri : tricolor (toSpace χ) (Rows.H F) := by
    intro i ni
    obtain ⟨a,ha,_,_,e,_⟩ := rep i ni
    exact ⟨a,ha,e⟩
  obtain ⟨a,ha,b,hb,ca,cb,ne⟩ := rep c nc
  intro fin
  apply ne
  apply pencil.finite_class (b := 0) (h := 1) one_ne_zero tri ha
    (ca.symm ▸ nc) _ hb (cb.trans ca.symm)
  exact fin.subset fun x hx => ⟨Rows.on_H x hx.1,hx.2.trans ca⟩

/-- Apply the verified place and local-observation results to the given
    measure, over any number field. This does not use the contradiction. -/
theorem local_results (h₁ : F1 ν) (h₂ : F2 ν) :
    CheckedArguments (givenMeasure h₁ h₂) :=
  verified_arguments (givenMeasure h₁ h₂)

#print axioms proposition_6_2
#print axioms local_results
end Local

#print axioms borel_coloring_space
#print axioms generator_match
#print axioms givenMeasure
#print axioms no_F1_F2
#print axioms cleared_height
#print axioms correct_of_F2
#print axioms decompose_of_F2
#print axioms no_F2
end ZeroPaper
