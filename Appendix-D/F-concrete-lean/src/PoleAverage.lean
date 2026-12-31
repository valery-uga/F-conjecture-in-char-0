import FRAvg

/-!
# Two finite averages of almost equicorrelated events

No assumption is imposed on the intersections across the two lists
except the same lower bound as on distinct pairs. In particular the
lists can overlap. Within one list only the diagonal costs 1/N.
-/
open scoped Classical BigOperators
open ConcreteF.Final
noncomputable section
namespace ConcreteF.ManyPole

variable {J : Type*} [Fintype J] {N : ℕ}
variable {w : J → ℝ} {m ρ : ℝ} (A B : Fin N → J → Prop)

def mean (x : J) : ℝ := 𝔼 i, flag (A i x)

theorem gram :
    wgt w (fun x => mean A x * mean B x) =
      𝔼 i, 𝔼 j, mass w (fun x => A i x ∧ B j x) := by
  simp only [mean, Fintype.expect_mul_expect]
  rw [wgt_expect w (fun x i => 𝔼 j, flag (A i x) * flag (B j x))]
  apply Finset.expect_congr rfl
  intro i _
  rw [wgt_expect w (fun x j => flag (A i x) * flag (B j x))]
  simp only [mass,flag_and,wgt]

theorem cross (hn : 0 < N) (lo : ∀ i j, m ≤ mass w (fun x => A i x ∧ B j x)) :
    m ≤ wgt w (fun x => mean A x * mean B x) := by
  let := NeZero.mk hn.ne'
  rw [gram]
  exact Finset.le_expect Finset.univ_nonempty fun i _ =>
    Finset.le_expect Finset.univ_nonempty fun j _ => lo i j

theorem mass_unit (pos : ∀ x, 0 ≤ w x) (unit : ∑ x, w x ≤ 1) (P : J → Prop) :
    mass w P ≤ 1 :=
  le_trans (Finset.sum_le_sum fun x _ => mul_le_of_le_one_right (pos x) (flag_le _)) unit

theorem square (hn : 0 < N) (pos : ∀ x, 0 ≤ w x) (unit : ∑ x, w x ≤ 1)
    (mp : 0 ≤ m) (rp : 0 ≤ ρ)
    (bound : ∀ i j, i ≠ j → mass w (fun x => A i x ∧ A j x) ≤ m + 2*ρ) :
    wgt w (fun x => mean A x * mean A x) ≤ m + 2*ρ + (N:ℝ)⁻¹ := by
  let := NeZero.mk hn.ne'
  rw [gram]
  refine Finset.expect_le Finset.univ_nonempty fun i _ => ?_
  have b (j) : mass w (fun x => A i x ∧ A j x) ≤ m + 2*ρ + flag (i = j) := by
    by_cases h : i = j
    · rw [flag_true h]
      exact (mass_unit pos unit _).trans (le_add_of_nonneg_left (by positivity))
    rw [flag_false h, add_zero]
    exact bound i j h
  refine (expect_mono b).trans_eq ?_
  rw [Finset.expect_add_distrib, Fintype.expect_const]
  rw [Fintype.expect_eq_sum_div_card,Finset.sum_eq_single i]
  · simp
  · exact fun _ _ h => flag_false (Ne.symm h)
  · simp

theorem oscillation (hn : 0 < N) (pos : ∀ x, 0 ≤ w x) (unit : ∑ x, w x ≤ 1)
    (mp : 0 ≤ m) (rp : 0 ≤ ρ)
    (aa : ∀ i j, i ≠ j → mass w (fun x => A i x ∧ A j x) ≤ m + 2*ρ)
    (bb : ∀ i j, i ≠ j → mass w (fun x => B i x ∧ B j x) ≤ m + 2*ρ)
    (ab : ∀ i j, m ≤ mass w (fun x => A i x ∧ B j x)) :
    wgt w (fun x => (mean A x - mean B x)^2) ≤ 4*ρ + 2*(N:ℝ)⁻¹ := by
  have e (x) : (mean A x - mean B x)^2 = mean A x * mean A x + mean B x * mean B x +
      (-2) * (mean A x * mean B x) := by ring
  simp only [e,wgt_add,mul_wgt]
  linarith only [square A hn pos unit mp rp aa, square B hn pos unit mp rp bb,
    cross A B hn ab]

#print axioms oscillation
end ConcreteF.ManyPole
