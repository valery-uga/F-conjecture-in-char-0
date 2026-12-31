import VecClipConsistency

/-!
# Nonnegative pieces subordinate to lengths on all cuts

Write F for the pointwise Euclidean length of the current family. The
auxiliary pieces f_j²/F sum to F, with value zero where F vanishes.
The sum on each cut is at most its Euclidean length. This version permits
the use of the original level τ when the given family is nonnegative.
-/
open scoped Classical BigOperators
open ConcreteF.Final
noncomputable section
namespace ConcreteF.TriEnergy.Positive

variable {k S : Type*} [Field k] [Fintype S] (T : Table k)
    {f : S → T.Point → ℝ}

def piece (f : S → T.Point → ℝ) (i : S) (p : T.Point) :=
  (f i p)^2 / radial T f (fullCut S) p

theorem piece_finite (hf : ∀ i, FiniteVec T (f i)) (i : S) :
    FiniteVec T (piece T f i) :=
  (hf i).of_zero fun p hp => by simp [piece,hp]

theorem piece_nn (f : S → T.Point → ℝ) (i : S) : 0 ≤ piece T f i :=
  fun p => div_nonneg (sq_nonneg _) (radial_nn T _ _ p)

theorem piece_sum (f : S → T.Point → ℝ) :
    ∑ i, piece T f i = radial T f (fullCut S) := by
  funext p
  rw [Finset.sum_apply]
  simp only [piece, ← Finset.sum_div]
  have e := radial_sq T f (fullCut S) p
  rw [sites_full] at e
  rw [← e,sq]
  by_cases h : radial T f (fullCut S) p = 0
  · rw [h,zero_mul,zero_div]
  exact mul_div_cancel_right₀ _ h

theorem piece_le {i : S} (nf : 0 ≤ f i) : piece T f i ≤ f i := by
  intro p
  let d := radial T f (fullCut S) p
  change (f i p)^2/d ≤ f i p
  have low : 0 ≤ d := radial_nn T _ _ p
  rcases low.eq_or_lt with z|pos
  · rw [← z,div_zero]
    exact nf p
  · rw [div_le_iff₀ pos,sq]
    exact mul_le_mul_of_nonneg_left (le_radial T (C := fullCut S) (i := i) rfl f p) (nf p)

theorem part_nn (f : S → T.Point → ℝ) (C : Cut S) :
    0 ≤ Signed.part T (piece T f) C := by
  unfold Signed.part
  refine Finset.sum_nonneg fun i _ => ?_
  split
  · exact piece_nn T f _
  exact le_rfl

theorem part_le (f : S → T.Point → ℝ) (C : Cut S) :
    Signed.part T (piece T f) C ≤ radial T f C := by
  intro p
  rw [Signed.part_apply,cutSum,← Finset.sum_filter]
  change (∑ i ∈ sites C, piece T f i p) ≤ _
  simp only [piece,← Finset.sum_div,← radial_sq]
  have low : 0 ≤ radial T f (fullCut S) p := radial_nn T _ _ p
  rcases low.eq_or_lt with z|pos
  · rw [← z,div_zero]
    exact radial_nn T _ _ p
  rw [div_le_iff₀ pos,sq]
  exact mul_le_mul_of_nonneg_left (radial_le_all T f C p) (radial_nn T _ _ p)

variable {A : Type*} [Fintype A] {q : A → ℝ}

theorem avg_piece_le (hq : IsLaw q) (s : A → Posn k) {i : S}
    (nf : 0 ≤ f i) (p : T.Point) :
    |avgShift T q s (piece T f i) p| ≤ avgShift T q s (f i) p := by
  rw [abs_of_nonneg (show 0 ≤ avgShift T q s (piece T f i) p from
    avgShift_nn T hq s (piece_nn T f i) p)]
  exact avgShift_mono T hq s (piece_le T nf) p

theorem avg_part_le (hq : IsLaw q) (s : A → Posn k)
    (f : S → T.Point → ℝ) (C : Cut S) (p : T.Point) :
    |avgShift T q s (Signed.part T (piece T f) C) p| ≤ avgShift T q s (radial T f C) p := by
  rw [abs_of_nonneg (show 0 ≤ avgShift T q s (Signed.part T (piece T f) C) p from
    avgShift_nn T hq s (part_nn T f C) p)]
  exact avgShift_mono T hq s (part_le T f C) p

#print axioms piece_sum
#print axioms avg_part_le
#print axioms avg_piece_le
end ConcreteF.TriEnergy.Positive
