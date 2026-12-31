import MarksBounds

/-!
# Clearing a finite list, with an explicit height cost

Section 10 uses the polynomial Q obtained by multiplying all monic
denominators, followed by one positive integer clearing the coordinates
of all coefficients in the power basis. The function 'packingRadius'
below computes the maximum degree and coefficient magnitude after
this operation. The list and power basis are its only inputs.
-/

open scoped Classical Polynomial
open Polynomial
open RationalSections RationalSections.Configuration RationalSections.LabelHeight
noncomputable section
namespace ConcreteF

variable {K : Type*} [Field K]

def denomProduct (s : Finset (RatFunc K)) : K[X] := ∏ x ∈ s, x.denom

def onCommonDenom (s : Finset (RatFunc K)) (x : RatFunc K) : K[X] :=
  (∏ y ∈ s.erase x, y.denom) * x.num

theorem denomProduct_ne_zero (s : Finset (RatFunc K)) : denomProduct s ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun _ _ => RatFunc.denom_ne_zero _)

theorem onCommonDenom_eq {s : Finset (RatFunc K)} {x : RatFunc K} (hx : x ∈ s) :
    liftP K (onCommonDenom s x) = liftP K (denomProduct s) * x := by
  have e : liftP K x.num = liftP K x.denom * x := by
    rw [mul_comm]
    exact (div_eq_iff (RatFunc.algebraMap_ne_zero x.denom_ne_zero)).mp x.num_div_denom
  rw [onCommonDenom,map_mul,e,denomProduct,← Finset.prod_erase_mul _ _ hx,
    map_mul,mul_assoc]

variable [CharZero K]

def coord (b : PowerBasis ℚ K) (P : K[X]) (j : ℕ) (i : Fin b.dim) : ℚ :=
  b.basis.equivFun (P.coeff j) i

def coeffDenom (b : PowerBasis ℚ K) (P : K[X]) : ℕ :=
  ∏ j ∈ Finset.range (P.natDegree+1), ∏ i, (coord b P j i).den

def clearingInt (b : PowerBasis ℚ K) (s : Finset (RatFunc K)) : ℕ :=
  ∏ x ∈ s, coeffDenom b (onCommonDenom s x)

theorem clearingInt_pos (b : PowerBasis ℚ K) (s : Finset (RatFunc K)) :
    0 < clearingInt b s :=
  Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ =>
    Finset.prod_pos fun _ _ => Rat.den_pos _

theorem coords_dvd (b : PowerBasis ℚ K) {s : Finset (RatFunc K)}
    {x : RatFunc K} (hx : x ∈ s) (j : ℕ) (i : Fin b.dim) :
    (coord b (onCommonDenom s x) j i).den ∣ clearingInt b s := by
  by_cases h : j < (onCommonDenom s x).natDegree+1
  · apply dvd_trans _ (Finset.dvd_prod_of_mem
      (fun x => coeffDenom b (onCommonDenom s x)) hx)
    unfold coeffDenom
    apply dvd_trans _ (Finset.dvd_prod_of_mem
      (fun j => ∏ i, (coord b (onCommonDenom s x) j i).den) (Finset.mem_range.mpr h))
    exact Finset.dvd_prod_of_mem (fun i => (coord b (onCommonDenom s x) j i).den)
      (Finset.mem_univ i)
  · rw [coord, coeff_eq_zero_of_natDegree_lt (by omega)]
    simp

def clearedCoord (n : ℕ) (q : ℚ) : ℤ := ↑(n / q.den) * q.num

theorem clearedCoord_eq {n : ℕ} {q : ℚ} (h : q.den ∣ n) :
    (clearedCoord n q : ℚ) = (n : ℚ) * q := by
  rw [clearedCoord,Int.cast_mul,Int.cast_natCast,← Rat.den_mul_eq_num q,
    ← mul_assoc,← Nat.cast_mul,Nat.div_mul_cancel h]

def clearingFactor (b : PowerBasis ℚ K) (s : Finset (RatFunc K)) : RatFunc K :=
  liftP K (Polynomial.C (clearingInt b s : K) * denomProduct s)

def clearedPoly (b : PowerBasis ℚ K) (s : Finset (RatFunc K)) (x : RatFunc K) : K[X] :=
  Polynomial.C (clearingInt b s : K) * onCommonDenom s x

theorem clearingFactor_ne_zero (b : PowerBasis ℚ K) (s : Finset (RatFunc K)) :
    clearingFactor b s ≠ 0 :=
  RatFunc.algebraMap_ne_zero (mul_ne_zero
    (Polynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr (clearingInt_pos b s).ne'))
    (denomProduct_ne_zero s))

theorem clearedPoly_eq (b : PowerBasis ℚ K) {s : Finset (RatFunc K)}
    {x : RatFunc K} (hx : x ∈ s) :
    liftP K (clearedPoly b s x) = clearingFactor b s * x := by
  rw [clearedPoly,clearingFactor,map_mul,map_mul,onCommonDenom_eq hx,mul_assoc]

def clearedEntry (b : PowerBasis ℚ K) (s : Finset (RatFunc K)) (x : RatFunc K)
    (j : ℕ) (i : Fin b.dim) : ℤ :=
  clearedCoord (clearingInt b s) (coord b (onCommonDenom s x) j i)

theorem clearedEntry_eq (b : PowerBasis ℚ K) {s : Finset (RatFunc K)}
    {x : RatFunc K} (hx : x ∈ s) (j : ℕ) (i : Fin b.dim) :
    (clearedEntry b s x j i : ℚ) = coord b (clearedPoly b s x) j i := by
  unfold clearedEntry
  rw [clearedCoord_eq (coords_dvd b hx j i),clearedPoly]
  unfold coord
  simp only [Polynomial.coeff_C_mul,← nsmul_eq_mul,map_nsmul,Pi.smul_apply]

theorem cleared_coeff (b : PowerBasis ℚ K) {s : Finset (RatFunc K)}
    {x : RatFunc K} (hx : x ∈ s) (j : ℕ) :
    (clearedPoly b s x).coeff j =
      ∑ i : Fin b.dim, (clearedEntry b s x j i : K) * b.gen ^ i.val := by
  refine (b.basis.sum_equivFun ((clearedPoly b s x).coeff j)).symm.trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  change coord b (clearedPoly b s x) j i • b.basis i = _
  rw [← clearedEntry_eq b hx j i,PowerBasis.basis_eq_pow,Int.cast_smul_eq_zsmul,
    zsmul_eq_mul]

def entryRadius (b : PowerBasis ℚ K) (s : Finset (RatFunc K)) (x : RatFunc K) (j : ℕ) : ℕ :=
  Finset.univ.sup (fun i => (clearedEntry b s x j i).natAbs)

def singleRadius (b : PowerBasis ℚ K) (s : Finset (RatFunc K)) (x : RatFunc K) : ℕ :=
  let d := (clearedPoly b s x).natDegree
  max d ((Finset.range (d+1)).sup (entryRadius b s x))

def packingRadius (b : PowerBasis ℚ K) (s : Finset (RatFunc K)) : ℕ :=
  s.sup (singleRadius b s)

theorem packed_coeff (b : PowerBasis ℚ K) {s : Finset (RatFunc K)}
    {x : RatFunc K} (hx : x ∈ s) {m : ℕ} (hm : packingRadius b s ≤ m) :
    CoeffBound b.gen b.dim m (clearedPoly b s x) := by
  have h := (Finset.sup_le_iff.mp hm) x hx
  simp only [singleRadius,max_le_iff] at h
  refine ⟨h.1,fun j => ?_⟩
  by_cases hj : j.val < (clearedPoly b s x).natDegree+1
  · have r := (Finset.sup_le_iff.mp h.2) _ (Finset.mem_range.mpr hj)
    exact ⟨clearedEntry b s x j.val,fun i =>
      (Finset.sup_le_iff.mp r) _ (Finset.mem_univ i),cleared_coeff b hx _⟩
  · exact ⟨fun _ => 0,fun i => by simp,by
      rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp⟩

theorem packed_mem (b : PowerBasis ℚ K) {s : Finset (RatFunc K)}
    {m : ℕ} (hm : packingRadius b s ≤ m) (x : RatFunc K) (hx : x ∈ s) :
    clearingFactor b s * x ∈ powerBox b.gen b.dim m := by
  rw [← clearedPoly_eq b hx]
  exact coeffBound_iff.mp (packed_coeff b hx hm)

theorem packed_transfer (b : PowerBasis ℚ K) {s : Finset (RatFunc K)}
    {m : ℕ} (hm : packingRadius b s ≤ m) (no : ¬decomposed s) :
    ¬decomposed (powerBox b.gen b.dim m) :=
  fun d => no (Bounds.decomposition_iff.mpr
    (scalable_test (clearingFactor_ne_zero b s) (packed_mem b hm) d))

def powerBasisFor {p : ℕ} (hp : p.Prime)
    {w : OneField.field p} (hw : IsPrimitiveRoot w (3*p)) :
    PowerBasis ℚ (OneField.field p) := by
  have h : 0 < 3*p := Nat.mul_pos (by decide) hp.pos
  have _ : NeZero (3*p) := ⟨h.ne'⟩
  have _ : NeZero ((3*p:ℕ) : ℚ) := ⟨Nat.cast_ne_zero.mpr h.ne'⟩
  have _ : IsCyclotomicExtension {3*p} ℚ (OneField.field p) :=
    CyclotomicField.isCyclotomicExtension (3*p) ℚ
  exact hw.powerBasis ℚ

theorem powerBasisFor_gen {p : ℕ} (hp : p.Prime)
    {w : OneField.field p} (hw : IsPrimitiveRoot w (3*p)) :
    (powerBasisFor hp hw).gen = w := by
  have h : 0 < 3*p := Nat.mul_pos (by decide) hp.pos
  have _ : NeZero (3*p) := ⟨h.ne'⟩
  have _ : NeZero ((3*p:ℕ) : ℚ) := ⟨Nat.cast_ne_zero.mpr h.ne'⟩
  have _ : IsCyclotomicExtension {3*p} ℚ (OneField.field p) :=
    CyclotomicField.isCyclotomicExtension (3*p) ℚ
  exact hw.powerBasis_gen ℚ

set_option exponentiation.threshold 1024 in
theorem packed_cyclotomic {p : ℕ} (hp : p.Prime) (large : 2^816 < p)
    {w : OneField.field p} (hw : IsPrimitiveRoot w (3*p))
    {s : Finset (RatFunc (OneField.field p))}
    {m : ℕ} (hm : packingRadius (powerBasisFor hp hw) s ≤ m)
    (no : ¬decomposed s) :
    ¬decomposed (powerBox w (2*(p-1)) m) := by
  have big : 3 < p := (show 3 < 2^816 by norm_num).trans large
  have e := (powerBasisFor hp hw).finrank.symm.trans (cyclotomic_dimension hp big)
  have t := packed_transfer (powerBasisFor hp hw) hm no
  rw [e,powerBasisFor_gen] at t
  exact t

#print axioms cleared_coeff
#print axioms packed_coeff
#print axioms packed_mem
#print axioms packed_transfer
#print axioms packed_cyclotomic

end ConcreteF
