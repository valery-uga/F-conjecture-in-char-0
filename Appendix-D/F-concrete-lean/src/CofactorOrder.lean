import Cofactor

/-!
# Independence of the row and column order in formula (11.1)

The sum over the two signs makes the value independent of every finite
enumeration chosen for the determinant. In particular the equivalences in
CofactorDefs may be replaced by the lexicographic orders in the manuscript.
-/
noncomputable section
open scoped Classical
namespace ConcreteF.Minors
variable {I J : Type*} [Fintype I]

/-- An arbitrary display order for the rows and the selected columns. -/
structure Ordering (s : Choice I J) where
  row : I ≃ Fin (s.val.card + 1)
  col : Fin s.val.card ≃ ↥s.val

def standard (s : Choice I J) : Ordering s :=
  ⟨order s, s.val.equivFin.symm⟩

def ordered (A : J → I → ℤ) (s : Choice I J) (o : Ordering s) (i : I) : ℤ :=
  (-1) ^ (o.row i).val * (Matrix.of fun r k =>
    A (o.col k).val (o.row.symm ((o.row i).succAbove r))).det

/-- Fill the extra row with a Kronecker delta, so the change of sign
can be computed in the square matrix and is independent of i. -/
def padded (A : J → I → ℤ) (s : Choice I J) (o : Ordering s) (i : I) :
    Matrix (Fin (s.val.card+1)) (Fin (s.val.card+1)) ℤ :=
  Matrix.of fun k l =>
    Fin.cases ((if l = o.row i then (1:ℤ) else 0)) (fun r => A (o.col r).val (o.row.symm l)) k

theorem padded_det (A : J → I → ℤ) (s : Choice I J) (o : Ordering s) (i : I) :
    (padded A s o i).det = ordered A s o i := by
  rw [Matrix.det_succ_row_zero, Finset.sum_eq_single (o.row i)]
  · have d : padded A s o i 0 (o.row i) = 1 := by simp [padded]
    rw [d, mul_one, ordered]
    apply congrArg (_ * ·)
    rw [← Matrix.det_transpose]
    rfl
  · intro j _ ne
    have d : padded A s o i 0 j = 0 := by simp [padded, ne]
    rw [d, mul_zero, zero_mul]
  · intro ne
    exact (ne (Finset.mem_univ _)).elim

def fixFirst {n : ℕ} (p : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) where
  toFun := Fin.cases 0 (fun k => (p k).succ)
  invFun := Fin.cases 0 (fun k => (p.symm k).succ)
  left_inv k := by cases k using Fin.cases <;> simp
  right_inv k := by cases k using Fin.cases <;> simp

theorem ordered_eq_or_neg (A : J → I → ℤ) (s : Choice I J) (o : Ordering s) :
    ordered A s o = cofactor A s ∨ ordered A s o = -(cofactor A s) := by
  let q := standard s
  let σ := fixFirst (o.col.trans q.col.symm)
  let τ := o.row.symm.trans q.row
  have eq (i : I) :
      padded A s o i = ((padded A s q i).submatrix σ id).submatrix id τ := by
    ext k l
    cases k using Fin.cases with
    | zero =>
      change (if l = o.row i then (1:ℤ) else 0) =
        (if q.row (o.row.symm l) = q.row i then (1:ℤ) else 0)
      simp only [Equiv.apply_eq_iff_eq, Equiv.symm_apply_eq]
    | succ k =>
      change A (o.col k).val (o.row.symm l) =
        A (q.col (q.col.symm (o.col k))).val (q.row.symm (q.row (o.row.symm l)))
      rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  have det (i : I) :
      ordered A s o i = ↑(Equiv.Perm.sign τ * Equiv.Perm.sign σ) * cofactor A s i := by
    change ordered A s o i = _ * ordered A s q i
    rw [← padded_det, ← padded_det A s q, eq, Matrix.det_permute', Matrix.det_permute]
    simp only [Int.cast_id, Units.val_mul, mul_assoc]
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ * Equiv.Perm.sign σ) with pos|neg
  · left
    funext i
    rw [det i, pos]
    simp
  · right
    funext i
    rw [det i, neg]
    simp

variable [Fintype J]

theorem sum_signs_eq {R : Type*} [AddCommMonoid R] (A : J → I → ℤ)
    (o : ∀ s : Choice I J, Ordering s) (g : (I → ℤ) → R) :
    (∑ k : Choice I J × Bool, g (signed A k)) =
      ∑ s, (g (ordered A s (o s)) + g (-(ordered A s (o s)))) := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro s _
  rw [Fintype.sum_bool]
  change g (cofactor A s) + g (-(cofactor A s)) = _
  rcases ordered_eq_or_neg A s (o s) with h|h
  · rw [h]
  · rw [h, neg_neg, add_comm]

theorem order_independent (A : J → I → ℤ) (h : I → ℤ)
    (o : ∀ s : Choice I J, Ordering s) :
    (∀ i, minorDivisor A h i = ∑ s : Choice I J,
        let u := ordered A s (o s)
        weight A h u * u i + weight A h (-u) * (-u) i) ∧
    minorSquares A h = ∑ s : Choice I J,
        let u := ordered A s (o s)
        (weight A h u)^2 + (weight A h (-u))^2 := by
  constructor
  · intro i
    exact sum_signs_eq A o (fun u => weight A h u * u i)
  · exact sum_signs_eq A o (fun u => (weight A h u)^2)

#print axioms order_independent
end ConcreteF.Minors
