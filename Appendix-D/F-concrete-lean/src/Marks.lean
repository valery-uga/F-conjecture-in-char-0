import MainTheorem

/-!
# The individual marks of the polynomial family

The column index of a matrix is the exponent of the base variable.
The row index is the exponent of the chosen primitive root. The set
'powerBox' in the earlier development uses these indices in reverse order.
All equalities and inclusions here hold at the indicated integer m.
-/

open scoped Classical Polynomial
open RationalSections RationalSections.Configuration RationalSections.LabelHeight
noncomputable section
namespace ConcreteF

/-- A matrix has D rows and m+1 columns, with entries in [-m,m]. -/
abbrev Mat (D m : ℕ) := Fin D → Fin (m+1) → ↥(Finset.Icc (-(m:ℤ)) (m:ℤ))

variable {K : Type*} [Field K]

/-- The section specified by an individual matrix in (1.1). -/
def mark (w : K) (D m : ℕ) (a : Mat D m) : RatFunc K :=
  liftP K (∑ j : Fin (m+1), Polynomial.C
    (∑ i : Fin D, ((a i j).val : K) * w ^ i.val) * Polynomial.X ^ j.val)

theorem mem_powerBox {w : K} {D m : ℕ} {x : RatFunc K} :
    x ∈ powerBox w D m ↔ ∃ a : Mat D m, mark w D m a = x := by
  constructor
  · intro h
    obtain ⟨a, _, eq⟩ := Finset.mem_image.mp h
    exact ⟨fun i j => a j i, eq⟩
  · rintro ⟨a, eq⟩
    exact Finset.mem_image.mpr ⟨fun j i => a i j, Finset.mem_univ _, eq⟩

theorem mark_mem (w : K) (D m : ℕ) (a : Mat D m) :
    mark w D m a ∈ powerBox w D m :=
  mem_powerBox.mpr ⟨a,rfl⟩

theorem mat_count (D m : ℕ) :
    Fintype.card (Mat D m) = (2*m+1)^(D*(m+1)) := by
  unfold Mat
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_coe, Int.card_Icc, ← pow_mul, Nat.mul_comm (m+1)]
  congr 1
  omega

theorem mark_count (D m : ℕ) :
    Fintype.card (Option (Mat D m)) = (2*m+1)^(D*(m+1))+1 := by
  rw [Fintype.card_option, mat_count]

private theorem power_injective [CharZero K] (B : PowerBasis ℚ K) (m : ℕ) :
    Function.Injective (mark B.gen B.dim m) := by
  have eq (a : Mat B.dim m) :
      mark B.gen B.dim m a =
      liftP K (gridPolynomial B.basis m (fun j i => a i j)) := by
    simp only [mark, grid_formula, PowerBasis.basis_eq_pow]
  intro a b e
  rw [eq, eq] at e
  have mtx := grid_injective B.basis m ((RatFunc.algebraMap_injective K) e)
  exact funext fun i => funext fun j => congrFun (congrFun mtx j) i

section Cyclotomic
variable {p : ℕ} {w : OneField.field p}
set_option exponentiation.threshold 1024

theorem mark_injective (hp : p.Prime) (large : 2^816 < p)
    (hw : IsPrimitiveRoot w (3*p)) (m : ℕ) :
    Function.Injective (mark w (2*(p-1)) m) := by
  have h : 0 < 3*p := Nat.mul_pos (by decide) hp.pos
  have _ : NeZero (3*p) := ⟨h.ne'⟩
  have _ : NeZero ((3*p:ℕ) : ℚ) := ⟨Nat.cast_ne_zero.mpr h.ne'⟩
  have _ : IsCyclotomicExtension {3*p} ℚ (OneField.field p) :=
    CyclotomicField.isCyclotomicExtension (3*p) ℚ
  have big : 3 < p := (show 3 < 2^816 by norm_num).trans large
  have d := (hw.powerBasis ℚ).finrank.symm.trans (cyclotomic_dimension hp big)
  have inj := power_injective (hw.powerBasis ℚ) m
  rw [hw.powerBasis_gen ℚ, d] at inj
  exact inj

/-- Translate the finite labels in the numerical argument to matrix names. -/
def markEquiv (hp : p.Prime) (large : 2^816 < p)
    (hw : IsPrimitiveRoot w (3*p)) (m : ℕ) :
    ↥(powerBox w (2*(p-1)) m) ≃ Mat (2*(p-1)) m :=
  (Equiv.ofBijective (fun a : Mat (2*(p-1)) m =>
      (⟨mark w _ _ a, mark_mem _ _ _ _⟩ : ↥(powerBox w (2*(p-1)) m))) (by
    constructor
    · intro a b e
      exact mark_injective hp large hw m (congrArg Subtype.val e)
    · rintro ⟨x,hx⟩
      obtain ⟨a,e⟩ := mem_powerBox.mp hx
      exact ⟨a,Subtype.ext e⟩)).symm

theorem mark_equiv_apply (hp : p.Prime) (large : 2^816 < p)
    (hw : IsPrimitiveRoot w (3*p)) (m : ℕ) (i : ↥(powerBox w (2*(p-1)) m)) :
    mark w (2*(p-1)) m (markEquiv hp large hw m i) = i.val :=
  congrArg Subtype.val ((markEquiv hp large hw m).symm_apply_apply i)

theorem powerBox_card (hp : p.Prime) (large : 2^816 < p)
    (hw : IsPrimitiveRoot w (3*p)) (m : ℕ) :
    (powerBox w (2*(p-1)) m).card = (2*m+1)^((2*(p-1))*(m+1)) :=
  (Fintype.card_coe _).symm.trans
    ((Fintype.card_congr (markEquiv hp large hw m)).trans (mat_count _ _))

end Cyclotomic

theorem powerBox_zero (w : K) (D m : ℕ) : 0 ∈ powerBox w D m := by
  let z : Mat D m := fun _ _ => ⟨0,Finset.mem_Icc.mpr (by omega)⟩
  exact mem_powerBox.mpr ⟨z,by simp [mark,z]⟩

/-- The individual monomials occur at the specified radius. -/
theorem powerBox_pure (w : K) {D m : ℕ} (hD : 0 < D) (hm : 1 ≤ m)
    (j : Fin (m+1)) : RatFunc.X ^ j.val ∈ powerBox w D m := by
  let k : Fin D := ⟨0,hD⟩
  let a : Mat D m := fun i r =>
    ⟨if i = k ∧ r = j then 1 else 0, Finset.mem_Icc.mpr (by split <;> omega)⟩
  apply mem_powerBox.mpr
  refine ⟨a,?_⟩
  unfold mark
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
    · simp [a,k,RatFunc.algebraMap_X,liftP]
    · intro i _ ne
      simp [a, ne]
  · intro r _ ne
    simp [a, ne]

theorem powerBox_initial (w : K) {D m : ℕ} (hD : 0 < D) (hm : 1 ≤ m) :
    {0,1,RatFunc.X} ⊆ powerBox w D m := by
  have h1 := powerBox_pure w hD hm ⟨0,by omega⟩
  have hX := powerBox_pure w hD hm ⟨1,by omega⟩
  simp only [pow_zero,pow_one] at h1 hX
  exact Finset.insert_subset (powerBox_zero w D m)
    (Finset.insert_subset h1 (Finset.singleton_subset_iff.mpr hX))

/-- Extend the interval of coefficients and append a zero coefficient
in degree m+1. -/
def pad {D m : ℕ} (a : Mat D m) : Mat D (m+1) := fun i j =>
  if h : j.val < m+1 then
    ⟨(a i ⟨j.val,h⟩).val,Finset.mem_Icc.mpr (by
      have := Finset.mem_Icc.mp (a i ⟨j.val,h⟩).property
      omega)⟩
  else ⟨0,Finset.mem_Icc.mpr (by omega)⟩

theorem mark_pad (w : K) {D m : ℕ} (a : Mat D m) :
    mark w D (m+1) (pad a) = mark w D m a := by
  unfold mark
  rw [Fin.sum_univ_castSucc]
  have t (i : Fin D) : (pad a i (Fin.last (m+1))).val = 0 := by simp [pad]
  have u (i : Fin D) (j : Fin (m+1)) : (pad a i j.castSucc).val = (a i j).val := by
    rw [pad,dif_pos (show j.castSucc.val < m+1 from j.isLt)]
    rfl
  simp only [t,u,Int.cast_zero,zero_mul,Finset.sum_const_zero,map_zero,add_zero,Fin.val_castSucc]

theorem powerBox_mono (w : K) (D : ℕ) {m n : ℕ} (hmn : m ≤ n) :
    powerBox w D m ⊆ powerBox w D n := by
  induction hmn with
  | refl => exact Finset.Subset.refl _
  | step _ ih =>
    intro x hx
    obtain ⟨a,eq⟩ := mem_powerBox.mp (ih hx)
    exact mem_powerBox.mpr ⟨pad a,(mark_pad w a).trans eq⟩

#print axioms mark_injective
#print axioms mark_count
#print axioms mark_equiv_apply
#print axioms powerBox_card
#print axioms powerBox_initial
#print axioms powerBox_mono

end ConcreteF
