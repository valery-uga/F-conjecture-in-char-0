import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Option
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith

/-!
# A separating ray from tight inequalities

We avoid any compactness assumption on the cover by first normalizing the value
on the height column. The maximal tight-set and row-selection arguments below
are real-scalar variants of RationalSections.Bounds.tight_point and
RationalSections.Bounds.select_rows in the project's FullProof.lean.
-/
open scoped Classical
noncomputable section
namespace ConcreteF.Minors

/-- A feasible finite real system with trivial kernel has a feasible
    point whose tight rows already have trivial kernel. No boundedness of
    the feasible region is required. -/
theorem tight_point {I J : Type*} [Fintype I] [Fintype J]
    (A : I → J → ℝ) (b : I → ℝ) (x : J → ℝ)
    (feas : ∀ i, b i ≤ ∑ j, A i j * x j)
    (ker : ∀ v : J → ℝ, (∀ i, (∑ j, A i j * v j) = 0) → v = 0) :
    ∃ y : J → ℝ, (∀ i, b i ≤ ∑ j, A i j * y j) ∧
      ∀ v : J → ℝ, (∀ i, b i = ∑ j, A i j * y j → (∑ j, A i j * v j) = 0) → v = 0 := by
  let row (i : I) (u : J → ℝ) := ∑ j, A i j * u j
  let ok (u : J → ℝ) := ∀ i, b i ≤ row i u
  let act (u : J → ℝ) := Finset.univ.filter fun i => b i = row i u
  have mem (u : J → ℝ) (i : I) : i ∈ act u ↔ b i = row i u := by simp [act]
  -- Only finitely many sets of tight rows can occur.
  let choices := Finset.univ.filter fun s : Finset I => ∃ u, ok u ∧ act u = s
  have allowed {u : J → ℝ} (hu : ok u) : act u ∈ choices :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,u,hu,rfl⟩
  obtain ⟨s,hs,maximal⟩ := choices.exists_max_image Finset.card ⟨act x, allowed feas⟩
  obtain ⟨y,hy,rfl⟩ := (Finset.mem_filter.mp hs).2
  refine ⟨y,hy,?_⟩
  intro v hv
  by_contra ne
  have moving : ∃ i, row i v ≠ 0 := by
    by_contra! h
    exact ne (ker v h)
  obtain ⟨i,hi⟩ := moving
  -- Choose the sign so that some slack decreases.
  obtain ⟨u,hu,neg⟩ : ∃ u : J → ℝ, (∀ a, b a = row a y → row a u = 0) ∧ row i u < 0 := by
    rcases lt_or_gt_of_ne hi with h|h
    · exact ⟨v,hv,h⟩
    have e (a : I) : row a (fun j => -v j) = -row a v := by
      simp only [row, mul_neg, Finset.sum_neg_distrib]
    refine ⟨fun j => -v j, fun a ha => ?_, ?_⟩
    · rw [e, show row a v = 0 from hv a ha, neg_zero]
    · rw [e]
      exact neg_neg_of_pos h
  -- The least step among the decreasing rows is attained.
  let dec := Finset.univ.filter fun a => row a u < 0
  have decreasing (a : I) : a ∈ dec ↔ row a u < 0 := by simp [dec]
  let step (a : I) := (row a y - b a) / (-row a u)
  obtain ⟨k,hk,first⟩ := dec.exists_min_image step ⟨i,(decreasing i).mpr neg⟩
  have nk := (decreasing k).mp hk
  have ht : 0 ≤ step k := div_nonneg (sub_nonneg.mpr (hy k)) (neg_pos.mpr nk).le
  let z := fun j => y j + step k * u j
  have shift (a : I) : row a z = row a y + step k * row a u := by
    simp only [row, z, mul_add, Finset.sum_add_distrib, Finset.mul_sum,
      mul_left_comm (A a _) (step k)]
  have hz : ok z := by
    intro a
    rw [shift]
    by_cases h : row a u < 0
    · have le := (le_div_iff₀ (neg_pos.mpr h)).mp (first a ((decreasing a).mpr h))
      rw [mul_neg] at le
      linarith only [le]
    exact (hy a).trans (le_add_of_nonneg_right (mul_nonneg ht (le_of_not_gt h)))
  have sub : act y ⊆ act z := by
    intro a ha
    have e := (mem y a).mp ha
    rw [mem, shift, hu a e, mul_zero, add_zero]
    exact e
  have hit : k ∈ act z := by
    have e : step k * (-row k u) = row k y - b k := div_mul_cancel₀ _ (neg_pos.mpr nk).ne'
    rw [mul_neg] at e
    rw [mem, shift]
    linarith only [e]
  have fresh : k ∉ act y := fun h => nk.ne (hu k ((mem y k).mp h))
  exact (Finset.card_lt_card ((Finset.ssubset_iff_of_subset sub).mpr ⟨k,hit,fresh⟩)).not_ge
    (maximal _ (allowed hz))


/-- A rectangular matrix with trivial kernel has a nonsingular square
    submatrix using all columns. Extract an independent spanning family
    of rows, then reindex it by the columns using rank-nullity. -/
theorem select_rows {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (A : I → J → ℝ)
    (ker : ∀ v : J → ℝ, (∀ i, (∑ j, A i j * v j) = 0) → v = 0) :
    ∃ e : J ↪ I, (Matrix.of (fun i j => A (e i) j)).det ≠ 0 := by
  let M := Matrix.of A
  have hker : LinearMap.ker M.mulVecLin = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    exact ker v (fun i => congrFun hv i)
  have r : M.rank = Fintype.card J := by
    have h := M.mulVecLin.finrank_range_add_finrank_ker
    rw [hker,finrank_bot,add_zero,Module.finrank_fintype_fun_eq_card] at h
    exact h
  obtain ⟨S,a,ha,hspan,hli⟩ := exists_linearIndependent' ℝ M.row
  let : Fintype S := Fintype.ofInjective a ha
  have hc : Fintype.card J = Fintype.card S := by
    rw [← r,M.rank_eq_finrank_span_row,← hspan]
    exact finrank_span_eq_card hli
  let e : J ≃ S := Fintype.equivOfCardEq hc
  refine ⟨⟨a ∘ e,ha.comp e.injective⟩,Matrix.nonsingular_iff_det_ne_zero.mp ?_⟩
  apply Matrix.Nonsingular.of_linearIndependent_row
  exact hli.comp e e.injective

/-- Return the set of independent tight constraints, with no preferred order. -/
theorem active_basis {I J : Type*} [Fintype I] [Fintype J]
    (A : J → I → ℝ) (b : J → ℝ) (x : I → ℝ)
    (feas : ∀ j, b j ≤ ∑ i, A j i * x i)
    (ker : ∀ v : I → ℝ, (∀ j, (∑ i, A j i * v i) = 0) → v = 0) :
    ∃ (y : I → ℝ) (T : Finset J), T.card = Fintype.card I ∧
      (∀ j, b j ≤ ∑ i, A j i * y i) ∧
      (∀ j ∈ T, (∑ i, A j i * y i) = b j) ∧
      ∀ v : I → ℝ, (∀ j ∈ T, (∑ i, A j i * v i) = 0) → v = 0 := by
  obtain ⟨y, hy, hk⟩ := tight_point A b x feas ker
  let R := {j : J // b j = ∑ i, A j i * y i}
  obtain ⟨e, ne⟩ := select_rows (fun j : R => A j.val)
    (fun v r => hk v (fun j hj => r ⟨j,hj⟩))
  let f : I ↪ J := e.trans (Function.Embedding.subtype _)
  refine ⟨y, Finset.univ.image f, ?_, hy, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ]
  · intro j hj
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
    exact (e i).property.symm
  · intro v hv
    by_contra nv
    apply ne
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    exact ⟨v, nv, funext fun i => hv (f i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩

/-- Normalize the objective to -1. The one affine constraint is forced into
each nonsingular set of tight constraints because its omission would imply
that the normalized feasible solution equals zero. -/
theorem normalized_basis {I J : Type*} [Fintype I] [Fintype J]
    (A : J → I → ℝ) (h : I → ℝ)
    (rank : ∀ x : I → ℝ, (∀ j, ∑ i, x i * A j i = 0) → x = 0)
    (sep : ∃ x : I → ℝ, (∀ j, 0 ≤ ∑ i, x i * A j i) ∧ (∑ i, x i * h i) < 0) :
    ∃ (S : Finset J), Fintype.card I = S.card + 1 ∧ ∃ y : I → ℝ,
      (∀ j, 0 ≤ ∑ i, y i * A j i) ∧ (∑ i, y i * h i) = -1 ∧
      (∀ j ∈ S, (∑ i, y i * A j i) = 0) ∧
      ∀ v : I → ℝ, (∑ i, v i * h i) = 0 →
        (∀ j ∈ S, (∑ i, v i * A j i) = 0) → v = 0 := by
  obtain ⟨x, hx, neg⟩ := sep
  let B : Option J → I → ℝ := fun j => j.elim (-h) A
  let b : Option J → ℝ := fun j => j.elim 1 (fun _ => 0)
  have ih (v : I → ℝ) : (∑ i, B none i * v i) = -(∑ i, v i * h i) := by
    simp only [B, Option.elim_none, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib,
      mul_comm (h _) (v _)]
  have ij (v : I → ℝ) (j : J) : (∑ i, B (some j) i * v i) = ∑ i, v i * A j i := by
    simp only [B, Option.elim_some, mul_comm (A _ _) (v _)]
  have ker (v : I → ℝ) (hv : ∀ j, (∑ i, B j i * v i) = 0) : v = 0 :=
    rank v (fun j => (ij v j).symm.trans (hv (some j)))
  let d := -(∑ i, x i * h i)
  have dp : 0 < d := neg_pos.mpr neg
  let u := fun i => d⁻¹ * x i
  have sm (j : Option J) : (∑ i, B j i * u i) = d⁻¹ * ∑ i, B j i * x i := by
    simp only [u, Finset.mul_sum, mul_left_comm (B j _) d⁻¹]
  have ok (j : Option J) : b j ≤ ∑ i, B j i * u i := by
    rw [sm]
    cases j with
    | none => rw [ih, show -(∑ i, x i * h i) = d from rfl, inv_mul_cancel₀ dp.ne']; exact le_rfl
    | some j => rw [ij]; exact mul_nonneg (inv_pos.mpr dp).le (hx j)
  obtain ⟨y, T, card, hy, active, trivial⟩ := active_basis B b u ok ker
  have ht : none ∈ T := by
    by_contra hn
    have zero : y = 0 := trivial y (by
      intro j hj
      cases j with
      | none => exact (hn hj).elim
      | some j => exact active _ hj)
    have f := hy none
    rw [zero, ih] at f
    simp [b] at f
    exact (not_le.mpr zero_lt_one) f
  have card' : Fintype.card I = (Finset.eraseNone T).card + 1 := by
    rw [← card, ← Finset.card_insertNone, Finset.insertNone_eraseNone,
      Finset.insert_eq_of_mem ht]
  refine ⟨Finset.eraseNone T, card', y, ?_, ?_, ?_, ?_⟩
  · intro j
    exact (hy (some j)).trans_eq (ij y j)
  · have e := active none ht
    rw [ih] at e
    change -(∑ i, y i * h i) = 1 at e
    linarith only [e]
  · intro j hj
    exact (ij y j).symm.trans (active (some j) (Finset.mem_eraseNone.mp hj))
  · intro v vh vA
    refine trivial v ?_
    intro j hj
    cases j with
    | none => rw [ih, vh, neg_zero]
    | some j => rw [ij, vA j (Finset.mem_eraseNone.mpr hj)]

end ConcreteF.Minors
