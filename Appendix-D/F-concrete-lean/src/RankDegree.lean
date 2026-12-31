import RankClasses

/-! # From integral finite tests to divisors on the same moduli space -/
open RationalSections RationalSections.LabelHeight
open ZeroMain
open scoped Classical
noncomputable section
namespace ConcreteF

variable {K : Type*} [Field K] (S : Finset (RatFunc K))

/-- The integer height vector of the differences of the marks. -/
def integralHeight (T : PsiIndex ↥S) : ℤ := height (T.val.image Subtype.val)

theorem integralHeight_real (T : PsiIndex ↥S) :
    (integralHeight S T : ℝ) = H (T.val.image Subtype.val) := by
  simp [integralHeight, H]

/-- Candidate coefficients, the sum of squares, and their required integer tests. -/
def integerTests (a : PsiIndex ↥S → ℤ) (N : ℤ) : Prop :=
  (∀ j : ↥(fCols ↥S), 0 ≤ ∑ T, a T * j.val T) ∧
  (∑ T, a T * integralHeight S T) = -N ∧ 0 < N

theorem cast_column_sum {I : Type*} [Fintype I] (a : PsiIndex I → ℤ)
    (c : RootedPartition I) :
    ((∑ T, a T * fColumn c T : ℤ) : ℝ) =
      colorTest a (fun i => c.val (some i)) := by
  simp only [Int.cast_sum, Int.cast_mul, fColumn_real, colorTest]

theorem cast_height_sum (a : PsiIndex ↥S → ℤ) :
    ((∑ T, a T * integralHeight S T : ℤ) : ℝ) =
      ∑ T, (a T : ℝ) * H (T.val.image Subtype.val) := by
  simp only [Int.cast_sum, Int.cast_mul, integralHeight_real]

theorem real_separator (bad : ¬decomposed S) :
    ∃ x : PsiIndex ↥S → ℝ,
      (∀ j : ↥(fCols ↥S), 0 ≤ ∑ i, x i * (j.val i : ℝ)) ∧
      (∑ i, x i * (integralHeight S i : ℝ)) < 0 := by
  obtain ⟨a, ha⟩ := integral_separator S bad
  refine ⟨fun i => (a i : ℝ), ?_, ?_⟩
  · intro j
    obtain ⟨c, rfl⟩ := asCol_surjective _ j
    change 0 ≤ ∑ i, (a i : ℝ) * (fColumn c i : ℝ)
    simp only [fColumn_real]
    exact (ha.partition c).le
  · simp only [integralHeight_real]
    exact ha.2

theorem integerTests_obstruct {a : PsiIndex ↥S → ℤ} {N : ℤ} (ha : integerTests S a N) :
    ¬decomposed S := by
  have nonneg (b : Rooted.Block ↥S) : 0 ≤ ∑ T, (a T : ℝ) * Rooted.observed b T.val := by
    let c := partitionOfBlock b
    have test := ha.1 (asCol _ c)
    have test' : 0 ≤ ((∑ T, a T * fColumn c T : ℤ) : ℝ) := Int.cast_nonneg test
    rw [cast_column_sum] at test'
    have h (T : PsiIndex ↥S) :
        Rooted.observed b T.val =
          if (fun i => c.val (some i)) '' (T.val : Set ↥S) = ({1,2,3} : Set (Fin 4))
          then 1 else 0 := by
      have q := observed_partition c T.val
      rwa [show blockOfPartition c = b from block_partition_inverse b] at q
    simp only [h]
    exact test'
  have neg : (∑ T, (a T : ℝ) * H (T.val.image Subtype.val)) < 0 := by
    rw [← cast_height_sum,ha.2.1,Int.cast_lt_zero]
    exact neg_neg_of_pos ha.2.2
  rintro ⟨n,w,b,p,e⟩
  apply neg.not_ge
  have eq (T : PsiIndex ↥S) :
      H (T.val.image Subtype.val) = ∑ j, w j * Rooted.observed (b j) T.val :=
    (e T.val T.property).symm
  simp only [eq,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg fun j _ => ?_
  have hn := mul_nonneg (p j) (nonneg (b j))
  rw [Finset.mul_sum] at hn
  exact hn.trans_eq (Finset.sum_congr rfl fun T _ => mul_left_comm _ _ _)

section
variable {A : Type} {L : Type*} [Field L] {M : Space L A}

/-- Degrees of D and its rational normalization, including the obstruction
in the real curve space. The scalar action uses the embedding ℚ → ℝ. -/
def divisorConclusion (e : ↥S ≃ A)
    (G : M.StandardFacts) (f : M.Curve) (a : PsiIndex ↥S → ℤ) (N : ℤ) : Prop :=
  let D := G.divisor e a
  let D₁ := (((N : ℚ)⁻¹ : ℚ) : ℝ) • D
  0 < N ∧
  (∀ c, 0 ≤ D (M.classes.F c)) ∧ D (M.cycle f) = -(N : ℝ) ∧
  (∀ c, 0 ≤ D₁ (M.classes.F c)) ∧ D₁ (M.cycle f) = -1 ∧
  M.cycle f ∉ M.classes.FCone

theorem integerTests_geometry [IsAlgClosed L] [Infinite L]
    {a : PsiIndex ↥S → ℤ} {N : ℤ} (ha : integerTests S a N)
    (e : ↥S ≃ A) (σ : K →+* L) (y : A → RatFunc K) (hy : ∀ i, y (e i) = i.val)
    (G : M.StandardFacts) {f : M.Curve}
    (hf : M.Realizes (fun i => mapRatFunc σ (y i)) f) :
    divisorConclusion S e G f a N := by
  let D := G.divisor e a
  have np : 0 < (N : ℝ) := Int.cast_pos.mpr ha.2.2
  have pos : ∀ c, 0 ≤ D (M.classes.F c) := by
    intro c
    rw [show D = G.divisor e a from rfl, G.divisor_F, ← cast_column_sum]
    exact Int.cast_nonneg (ha.1 (asCol _ (readParts e c)))
  have value : D (M.cycle f) = -(N : ℝ) := by
    rw [show D = G.divisor e a from rfl, G.divisor_family e a σ y hy hf,
      ← cast_height_sum,ha.2.1,Int.cast_neg]
  refine ⟨ha.2.2, pos, value, ?_, ?_, ?_⟩
  · intro c
    rw [LinearMap.smul_apply, smul_eq_mul, Rat.cast_inv, Rat.cast_intCast]
    exact mul_nonneg (inv_pos.mpr np).le (pos c)
  · rw [LinearMap.smul_apply, smul_eq_mul, Rat.cast_inv, Rat.cast_intCast,
      value, mul_neg,inv_mul_cancel₀ np.ne']
  · intro mem
    exact (value.trans_lt (neg_neg_of_pos np)).not_ge (M.classes.nonneg_of_mem D pos mem)

end
#print axioms integerTests_obstruct
#print axioms real_separator
#print axioms integerTests_geometry
end ConcreteF
