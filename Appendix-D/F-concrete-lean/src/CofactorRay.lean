import CofactorDefs

/-!
# At least one oriented cofactor strictly separates

After adjoining the row -h to the transpose of the selected columns,
the cofactor vector is the Cramer numerator for the first unit vector.
-/
open scoped Classical
noncomputable section
namespace ConcreteF.Minors

open Matrix
variable {I J : Type*} [Fintype I]

def augmented (A : J → I → ℤ) (h : I → ℤ) (s : Choice I J) :
    Matrix (Fin (s.val.card+1)) (Fin (s.val.card+1)) ℤ :=
  Matrix.of fun j k =>
    Fin.cases (-h ((order s).symm k)) (fun r => A (column s r) ((order s).symm k)) j

/-- Laplace expansion in the added row gives exactly the signed deleted-row
determinant. This identity includes singular matrices. -/
theorem cofactor_eq_cramer (A : J → I → ℤ) (h : I → ℤ) (s : Choice I J) (i : I) :
    cofactor A s i = (augmented A h s).cramer (Pi.single 0 1) (order s i) := by
  rw [cramer_eq_adjugate_mulVec, mulVec_single_one]
  change _ = (augmented A h s).adjugate (order s i) 0
  rw [Matrix.adjugate_apply, Matrix.det_succ_row_zero, Finset.sum_eq_single (order s i)]
  · rw [Matrix.updateRow_self, Pi.single_eq_same, mul_one]
    unfold cofactor
    apply congrArg (_ * ·)
    rw [← Matrix.det_transpose (deleted A s i)]
    congr 1
  · intro j _ hj
    rw [Matrix.updateRow_self, Pi.single_eq_of_ne hj, mul_zero, zero_mul]
  · intro h'
    exact (h' (Finset.mem_univ _)).elim

def system (A : J → I → ℤ) (h : I → ℤ) (s : Choice I J) :
    Matrix (Fin (s.val.card+1)) (Fin (s.val.card+1)) ℝ :=
  (augmented A h s).map (Int.castRingHom ℝ)

theorem system_start (A : J → I → ℤ) (h : I → ℤ) (s : Choice I J)
    (v : Fin (s.val.card+1) → ℝ) :
    ((system A h s) *ᵥ v) 0 = -(∑ i, v (order s i) * (h i : ℝ)) := by
  rw [← Finset.sum_neg_distrib]
  refine (Fintype.sum_equiv (order s) _ _ ?_).symm
  intro i
  simp only [system, Matrix.map_apply, augmented, Matrix.of_apply, Fin.cases_zero,
    Equiv.symm_apply_apply, Int.coe_castRingHom, Int.cast_neg, neg_mul, mul_comm]

theorem system_succ (A : J → I → ℤ) (h : I → ℤ) (s : Choice I J)
    (v : Fin (s.val.card+1) → ℝ) (k : Fin s.val.card) :
    ((system A h s) *ᵥ v) k.succ = ∑ i, v (order s i) * (A (column s k) i : ℝ) := by
  refine (Fintype.sum_equiv (order s) _ _ ?_).symm
  intro i
  simp only [system, Matrix.map_apply, augmented, Matrix.of_apply, Fin.cases_succ,
    Equiv.symm_apply_apply, Int.coe_castRingHom, mul_comm]

theorem system_det_ne (A : J → I → ℤ) (h : I → ℤ) (s : Choice I J)
    (ker : ∀ v : I → ℝ, (∑ i, v i * (h i : ℝ)) = 0 →
        (∀ j ∈ s.val, (∑ i, v i * (A j i : ℝ)) = 0) → v = 0) :
    (system A h s).det ≠ 0 := by
  intro he
  obtain ⟨v, nonzero, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
  have hz : (fun i => v (order s i)) = 0 := by
    apply ker
    · have hs := system_start A h s v
      rw [hv] at hs
      exact neg_eq_zero.mp hs.symm
    intro j hj
    let k := s.val.equivFin ⟨j,hj⟩
    have hk : column s k = j := by simp [column, k]
    have hs := system_succ A h s v k
    rw [hv,hk] at hs
    exact hs.symm
  apply nonzero
  funext k
  obtain ⟨i,rfl⟩ := (order s).surjective k
  exact congrFun hz i

theorem system_solves (A : J → I → ℤ) (h : I → ℤ) (s : Choice I J)
    (y : I → ℝ) (yh : (∑ i, y i * (h i : ℝ)) = -1)
    (yA : ∀ j ∈ s.val, (∑ i, y i * (A j i : ℝ)) = 0) :
    system A h s *ᵥ (y ∘ (order s).symm) = Pi.single 0 1 := by
  funext k
  cases k using Fin.cases with
  | zero => simp only [system_start, Function.comp_apply, Equiv.symm_apply_apply, yh, neg_neg,
      Pi.single_eq_same]
  | succ k =>
    rw [system_succ, Pi.single_eq_of_ne (Fin.succ_ne_zero k)]
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using
      yA (column s k) (s.val.equivFin.symm k).property

/-- Cast the Cramer numerators and use the adjugate identity over the reals. -/
theorem cofactor_multiple (A : J → I → ℤ) (h : I → ℤ) (s : Choice I J)
    (y : I → ℝ) (yh : (∑ i, y i * (h i : ℝ)) = -1)
    (yA : ∀ j ∈ s.val, (∑ i, y i * (A j i : ℝ)) = 0) (i : I) :
    (cofactor A s i : ℝ) = (system A h s).det * y i := by
  let σ := Int.castRingHom ℝ
  let N := system A h s
  let b : Fin (s.val.card+1) → ℤ := Pi.single 0 1
  have cast : σ ∘ b = Pi.single 0 1 := by
    funext k
    simp [b, σ, Pi.single_apply]
  have eq : N.cramer (σ ∘ b) = N.det • (y ∘ (order s).symm) := by
    rw [cramer_eq_adjugate_mulVec, cast, ← system_solves A h s y yh yA,
        show system A h s = N from rfl, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
  rw [cofactor_eq_cramer A h s i]
  calc
    _ = N.cramer (σ ∘ b) (order s i) := by
      rw [cramer_apply, cramer_apply]
      change σ ((augmented A h s).updateCol (order s i) b).det = _
      rw [σ.map_det]
      change (((augmented A h s).updateCol (order s i) b).map σ).det = _
      rw [map_updateCol]
      rfl
    _ = _ := by rw [eq]; simp only [Pi.smul_apply, Function.comp_apply, Equiv.symm_apply_apply,
      smul_eq_mul, N]

variable [Fintype J]

/-- Orient a nonsingular tight cofactor so that it is a positive scalar
multiple of the normalized feasible vector. -/
theorem exists_oriented (A : J → I → ℤ) (h : I → ℤ)
    (rank : ∀ x : I → ℝ, (∀ j, ∑ i, x i * (A j i : ℝ) = 0) → x = 0)
    (sep : ∃ x : I → ℝ, (∀ j, 0 ≤ ∑ i, x i * (A j i : ℝ)) ∧
      (∑ i, x i * (h i : ℝ)) < 0) :
    ∃ o : Choice I J × Bool, (∀ j, 0 ≤ ∑ i, signed A o i * A j i) ∧
      (∑ i, signed A o i * h i) < 0 := by
  obtain ⟨S, card, y, good, yh, yA, ker⟩ :=
    normalized_basis (fun j i => (A j i : ℝ)) (fun i => (h i : ℝ)) rank sep
  let s : Choice I J := ⟨S,card⟩
  have det := system_det_ne A h s ker
  have eq := cofactor_multiple A h s y yh yA
  obtain ⟨o,t,ht,multiple⟩ : ∃ o : Choice I J × Bool, ∃ t : ℝ,
      0 < t ∧ ∀ i, (signed A o i : ℝ) = t * y i := by
    rcases lt_or_gt_of_ne det with neg|pos
    · refine ⟨(s,false),-(system A h s).det,neg_pos.mpr neg,fun i => ?_⟩
      change ((-cofactor A s i : ℤ) : ℝ) = _
      rw [Int.cast_neg, eq, neg_mul]
    · exact ⟨(s,true),(system A h s).det,pos,eq⟩
  have pairing (a : I → ℤ) :
      ((∑ i, signed A o i * a i : ℤ) : ℝ) = t * ∑ i, y i * (a i : ℝ) := by
    rw [Int.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Int.cast_mul, multiple, mul_assoc]
  refine ⟨o,?_,?_⟩
  · intro j
    suffices hh : (0:ℝ) ≤ ↑((∑ i, signed A o i * A j i) : ℤ) by exact_mod_cast hh
    rw [pairing]
    exact mul_nonneg ht.le (good j)
  · suffices hh : ↑((∑ i, signed A o i * h i) : ℤ) < (0:ℝ) by exact_mod_cast hh
    rw [pairing, yh, mul_neg, mul_one]
    exact neg_neg_of_pos ht

#print axioms exists_oriented
end ConcreteF.Minors
