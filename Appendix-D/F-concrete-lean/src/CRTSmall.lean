import LocalEightLift
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic

/-!
# Small representatives of cyclotomic integers

We work with a quotient map q from the ring of integers to any commutative
ring of characteristic dividing C. In the integral power basis reduce the
coefficients separately to {0,...,C-1}. Every resulting lifted integer has
arithmetic depth at most C + 2n + 1 in the primitive nth root.
-/
open NumberField
open scoped NumberField Classical
open ConcreteF.Final
noncomputable section
namespace ConcreteF.CRT

section
variable {K : Type*} [Field K]

theorem nat_depth (w : K) (j : ℕ) : (j : RatFunc K) ∈ opSet w j := by
  induction j with
  | zero => rw [Nat.cast_zero]; exact opSet_zero _ _
  | succ i ih =>
    rw [Nat.cast_succ]
    exact opSet_add ih (opSet_one _ _)

theorem pow_depth (w : K) (j : ℕ) :
    RatFunc.C w ^ j ∈ opSet w j := by
  induction j with
  | zero => rw [pow_zero]; exact opSet_one _ _
  | succ i ih =>
    rw [pow_succ]
    exact opSet_mul ih (opSet_C _ _)

theorem sum_depth {ι : Type*} (w : K) (d : ℕ) (s : Finset ι)
    (f : ι → RatFunc K) (h : ∀ i ∈ s, f i ∈ opSet w d) :
    (∑ i ∈ s, f i) ∈ opSet w (d + s.card) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact opSet_zero _ _
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, ← Nat.add_assoc]
    exact opSet_add (opSet_mono w (Nat.le_add_right _ _) (h i (Finset.mem_insert_self _ _)))
      (ih (fun t ht => h t (Finset.mem_insert_of_mem ht)))

end

def digit (C : ℕ) (a : ℤ) := (a % (C : ℤ)).toNat

theorem digit_lt {C : ℕ} (hc : 0 < C) (a : ℤ) : digit C a < C := by
  have h := Int.emod_lt_of_pos a (by omega : 0 < (C : ℤ))
  unfold digit
  omega

theorem digit_cast {A : Type*} [CommRing A] {C : ℕ}
    (hc : 0 < C) (kill : (C : A) = 0) (a : ℤ) : (digit C a : A) = (a : A) := by
  have hm : 0 ≤ a % (C : ℤ) := Int.emod_nonneg a (by omega)
  have es := congrArg (fun n : ℤ => (n : A)) (Int.emod_add_mul_ediv a (C : ℤ))
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, kill, zero_mul, add_zero] at es
  unfold digit
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hm]
  exact es

/-- Depth uniform in the number of residue rings and in the preimage first chosen. -/
def liftDepth (n C : ℕ) := C + 2*n + 1

variable {k A : Type*} [Field k] [CharZero k] [CommRing A]
variable {n : ℕ} [NeZero n] [IsCyclotomicExtension {n} ℚ k]
variable {w : k} (hw : IsPrimitiveRoot w n)

def reduceCoeffs (C : ℕ) (x : 𝓞 k) : 𝓞 k :=
  let b := hw.integralPowerBasis
  ∑ i, (digit C (b.basis.repr x i) : 𝓞 k) * b.basis i

theorem reduceCoeffs_mod (q : 𝓞 k →+* A) {C : ℕ} (hc : 0 < C)
    (kill : (C : A) = 0) (x : 𝓞 k) :
    q (reduceCoeffs hw C x) = q x := by
  let b := hw.integralPowerBasis
  calc
    _ = q (∑ i, b.basis.repr x i • b.basis i) := by
      simp only [reduceCoeffs, b, map_sum, map_mul, map_natCast, digit_cast hc kill,
        zsmul_eq_mul, map_intCast]
    _ = q x := by rw [b.basis.sum_repr]

theorem reduceCoeffs_small (C : ℕ) (hc : 0 < C) (x : 𝓞 k) :
    RatFunc.C (algebraMap (𝓞 k) k (reduceCoeffs hw C x)) ∈ opSet w (liftDepth n C) := by
  let b := hw.integralPowerBasis
  have dim : b.dim ≤ n := (hw.integralPowerBasis_dim).trans_le (Nat.totient_le n)
  have arg (i : Fin b.dim) : algebraMap (𝓞 k) k (b.basis i) = w ^ i.val := by
    rw [b.basis_eq_pow, map_pow, hw.integralPowerBasis_gen]
    rfl
  change RatFunc.C (algebraMap (𝓞 k) k
    (∑ i, (digit C (b.basis.repr x i) : 𝓞 k) * b.basis i)) ∈ _
  simp only [map_sum, map_mul, map_natCast, arg, map_pow]
  refine opSet_mono w (d := (C+n+1) + (Finset.univ : Finset (Fin b.dim)).card) ?_
    (sum_depth w (C+n+1) _ _ ?_)
  · rw [Finset.card_univ, Fintype.card_fin, liftDepth]
    omega
  intro i _
  have h := digit_lt hc (b.basis.repr x i)
  exact opSet_mul (opSet_mono w (by omega) (nat_depth w _))
    (opSet_mono w (by omega) (pow_depth w _))

/-- Every small-coefficient representative maps to the required residue.
No divisibility assumption on the initial representative is used. -/
def boundedLift (q : 𝓞 k →+* A) (surj : Function.Surjective q)
    {C : ℕ} (hc : 0 < C) (kill : (C : A) = 0) : QuotientLift (𝓞 k) k A where
  emb := algebraMap _ _
  inj := RingOfIntegers.coe_injective
  red := q
  lift a := reduceCoeffs hw C (surj a).choose
  sec a := (reduceCoeffs_mod hw q hc kill _).trans (surj a).choose_spec

theorem boundedLift_small (q : 𝓞 k →+* A) (surj : Function.Surjective q)
    {C : ℕ} (hc : 0 < C) (kill : (C : A) = 0) :
    (boundedLift hw q surj hc kill).SmallLifts w (liftDepth n C) :=
  fun a => reduceCoeffs_small hw C hc (surj a).choose

#print axioms reduceCoeffs_mod
#print axioms reduceCoeffs_small
#print axioms boundedLift_small
end ConcreteF.CRT
