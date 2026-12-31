import RayMatrixGain

/-!
# The finite one-ray estimate

Iterate the gain bound while at least η of the interpolation law is
uncovered. Each inserted pair cuts the uncovered measure by at least
η². The resulting finite set works jointly for the whole interpolation
support.
-/
open scoped Classical
open ConcreteF.Final ConcreteF.RayLaw
noncomputable section
namespace ConcreteF.RayMatrix

variable {k : Type*} [Field k] {T : ℕ → Law k} {H Z R : Law k}
    {f : k → ℝ} {δ η c : ℝ} {D M L m : ℕ}

theorem uncovered_empty (Z : Law k) (f : k → ℝ) : uncovered Z f ∅ = 1 := by
  simp [uncovered,misses,Z.avg_const,flag]

theorem uncovered_insert (Z : Law k) (bin : Binary f)
    (E : Finset (k × k)) (e : k × k) :
    uncovered Z f (insert e E) =
      uncovered Z f E - gain Z f (fun z => flag (misses f E z)) e := by
  unfold uncovered gain
  rw [← Z.avg_sub]
  apply Z.congr
  intro z _
  have p : misses f (insert e E) z ↔ f (e.1+(e.2-e.1)*z) = 0 ∧ misses f E z := by
    simp only [misses,Finset.forall_mem_insert]
  rw [propext p,flag_and]
  rcases bin (e.1+(e.2-e.1)*z) with h|h <;> simp [h]

theorem greedy (size : Sizes η δ D M L m) (bin : Binary f)
    (step : ∀ E : Finset (k × k), η ≤ uncovered Z f E →
      ∃ e, Allowed T H L e ∧ f e.1 ≠ f e.2 ∧
        η^2 ≤ gain Z f (fun z => flag (misses f E z)) e) :
    ∃ E : Finset (k × k), E.Nonempty ∧ E.card ≤ m ∧
      (∀ e ∈ E, Allowed T H L e ∧ f e.1 ≠ f e.2) ∧ uncovered Z f E < η := by
  by_contra! fail
  let ok (E : Finset (k × k)) := ∀ e ∈ E, Allowed T H L e ∧ f e.1 ≠ f e.2
  have many (E : Finset (k × k)) (hE : E.card ≤ m) (good : ok E) : η ≤ uncovered Z f E := by
    rcases E.eq_empty_or_nonempty with empty|ne
    · rw [empty,uncovered_empty]
      linarith only [size.eta_small]
    exact fail E ne hE good
  have take (j : ℕ) (hj : j ≤ m) :
      ∃ E : Finset (k × k), E.card ≤ j ∧ ok E ∧ uncovered Z f E ≤ 1-j*η^2 := by
    induction j with
    | zero => exact ⟨∅,by simp,by simp [ok],by simp [uncovered_empty]⟩
    | succ j ih =>
      obtain ⟨E,count,good,h⟩ := ih (by omega)
      obtain ⟨e,allow,opp,g⟩ := step E (many E (by omega) good)
      refine ⟨insert e E,(Finset.card_insert_le _ _).trans (Nat.succ_le_succ count),?_,?_⟩
      · intro a ha
        rcases Finset.mem_insert.mp ha with rfl|mem
        · exact ⟨allow,opp⟩
        exact good a mem
      rw [uncovered_insert Z bin,Nat.cast_succ]
      linarith only [h,g]
  obtain ⟨E,count,good,h⟩ := take m le_rfl
  linarith only [h,many E count good,size.eta_pos,size.steps]

variable [CharZero k]

theorem one_ray (size : Sizes η δ D M L m) (tests : Tests T H Z R δ M L)
    (bin : Binary f) (low : 4*η ≤ c) (high : c ≤ 1-4*η)
    (flat : ∀ j < L, Flat (T (j+1)) R f c δ) (fz : Flat Z R f c δ) :
    ∃ E : Finset (k × k), E.Nonempty ∧ E.card ≤ m ∧
      (∀ e ∈ E, Allowed T H L e ∧ f e.1 ≠ f e.2) ∧ uncovered Z f E < η := by
  apply greedy size bin
  intro E large
  have hξ : UnitBound (fun z => flag (misses f E z)) :=
    fun _ => (abs_of_nonneg (flag_nn _)).trans_le (flag_le _)
  exact gain_exists size tests bin low high flat fz hξ large

#print axioms matrix_bound
#print axioms one_ray
end ConcreteF.RayMatrix
