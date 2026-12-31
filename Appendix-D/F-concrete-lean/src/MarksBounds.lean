import Marks

/-!
# Degree, exact coefficient test and transfer by a common multiplier

These lemmas work directly at a specified radius. No threshold inferred
by compactness appears in them.
-/

open scoped Classical Polynomial
open Polynomial
open RationalSections RationalSections.Configuration RationalSections.LabelHeight
noncomputable section
namespace ConcreteF

variable {K : Type*} [Field K]

theorem powerBox_poly (w : K) (D m : ℕ) : Bounds.PolyList (powerBox w D m) m := by
  rintro ⟨x,hx⟩
  obtain ⟨a,rfl⟩ := mem_powerBox.mp hx
  simp only [mark,liftP,RatFunc.num_algebraMap]
  refine ⟨trivial,natDegree_sum_le_of_forall_le _ _ fun j _ => ?_⟩
  apply (natDegree_C_mul_le _ _).trans
  rw [natDegree_X_pow]
  exact Nat.le_of_lt_succ j.isLt

/-- Full cotangent degree. The two differences 1 and t^m already
force degree at least m in any homogeneous representation. -/
theorem powerBox_height (w : K) {D m : ℕ} (hD : 0 < D) (hm : 1 ≤ m) :
    height (powerBox w D m) = m := by
  apply le_antisymm
  · apply at_most (0 : RatFunc K) one_ne_zero
    intro x hx
    rw [sub_zero,one_mul]
    exact ⟨x.num,powerBox_poly w D m ⟨x,hx⟩⟩
  obtain ⟨u,hu,h⟩ := pair_bound (powerBox w D m)
  have hmX : RatFunc.X ^ m ∈ powerBox w D m :=
    powerBox_pure w hD hm (Fin.last m)
  have h1 : 1 ∈ powerBox w D m :=
    powerBox_initial w hD hm (by simp)
  have many := h _ hmX _ (powerBox_zero w D m)
  have one := h _ h1 _ (powerBox_zero w D m)
  rw [sub_zero] at many one
  have a : Short (height (powerBox w D m)) (u * liftP K (Polynomial.X ^ m)) := by
    rw [map_pow,RatFunc.algebraMap_X]
    exact many
  have b : Short (height (powerBox w D m)) (u * liftP K 1) := by
    rw [map_one]
    exact one
  simpa only [natDegree_X_pow] using
    Short.primitive isCoprime_one_right (pow_ne_zero m Polynomial.X_ne_zero) hu a b

/-- For the marked family this integer is given directly by the
degree-minus-gcd calculation, for every retained subset of size at least 3. -/
theorem powerBox_computed (w : K) (D m : ℕ) (T : PsiIndex ↥(powerBox w D m)) :
    Bounds.computed (powerBox w D m) T = height (T.val.image Subtype.val) :=
  Bounds.computed_eq (powerBox_poly w D m) T

theorem powerBox_exact (w : K) (D : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (Bounds.winners m (Bounds.computed (powerBox w D m))).Nonempty ↔
      ¬decomposed (powerBox w D m) :=
  Bounds.exact_test hm (powerBox_poly w D m)

/-- Coefficient bound for a polynomial in the indicated powers of w.
We require only that each coordinate have a bounded integer representation. -/
def CoeffBound (w : K) (D m : ℕ) (P : K[X]) : Prop :=
  P.natDegree ≤ m ∧ ∀ j : Fin (m+1), ∃ a : Fin D → ℤ,
    (∀ i, (a i).natAbs ≤ m) ∧
    P.coeff j.val = ∑ i : Fin D, (a i : K) * w ^ i.val

theorem coeffBound_iff {w : K} {D m : ℕ} {P : K[X]} :
    CoeffBound w D m P ↔ liftP K P ∈ powerBox w D m := by
  constructor
  · rintro ⟨d,h⟩
    choose a hd ha using h
    let A : Mat D m := fun i j =>
      ⟨a j i,Finset.mem_Icc.mpr (by have := hd j i; omega)⟩
    refine mem_powerBox.mpr ⟨A,?_⟩
    unfold mark
    apply congrArg (liftP K)
    have hP : P = ∑ j : Fin (m+1), Polynomial.C (P.coeff j.val) * Polynomial.X ^ j.val := by
      rw [Fin.sum_univ_eq_sum_range
        (fun j => Polynomial.C (P.coeff j) * Polynomial.X ^ j) (m+1)]
      exact P.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le d)
    refine Eq.trans ?_ hP.symm
    exact Finset.sum_congr rfl fun j _ => by rw [ha j]
  · intro h
    have d := (powerBox_poly w D m ⟨_,h⟩).2
    change (liftP K P).num.natDegree ≤ m at d
    rw [RatFunc.num_algebraMap] at d
    refine ⟨d,fun j => ?_⟩
    obtain ⟨A,e⟩ := mem_powerBox.mp h
    refine ⟨fun i => (A i j).val, fun i => ?_,?_⟩
    · have := Finset.mem_Icc.mp (A i j).property
      change (A i j).val.natAbs ≤ m
      omega
    · unfold mark at e
      rw [← RatFunc.algebraMap_injective K e,finsetSum_coeff]
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
      · rw [coeff_C_mul_X_pow,if_pos rfl]
      intro i _ ne
      rw [coeff_C_mul_X_pow,if_neg (show j.val ≠ i.val from
        fun eq => ne (Fin.ext eq.symm))]

/-- A single common multiplier is essential. If a family with no height
decomposition can be cleared into this coefficient box, the larger box
itself has no height decomposition. -/
theorem transfer_scaled {w : K} {D m : ℕ} {s : Finset (RatFunc K)}
    {u : RatFunc K} (hu : u ≠ 0)
    (P : ↥s → K[X]) (clear : ∀ x, liftP K (P x) = u * x.val)
    (bound : ∀ x, CoeffBound w D m (P x)) (no : ¬decomposed s) :
    ¬decomposed (powerBox w D m) := by
  intro d
  apply no
  apply Bounds.decomposition_iff.mpr
  apply scalable_test hu _ d
  intro x hx
  rw [← show liftP K (P ⟨x,hx⟩) = u * x from clear ⟨x,hx⟩]
  exact coeffBound_iff.mp (bound _)

#print axioms powerBox_poly
#print axioms powerBox_height
#print axioms powerBox_computed
#print axioms powerBox_exact
#print axioms coeffBound_iff
#print axioms transfer_scaled

end ConcreteF
