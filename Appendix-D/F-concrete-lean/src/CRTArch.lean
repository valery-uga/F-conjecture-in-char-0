import CRTFourier

/-!
# Approximation at all archimedean places by short algebraic integers

The data may prescribe targets at any finite family of distinct places.
Rounding uses the n-term Fourier expansion, so every absolute error is ≤ n.
-/
open scoped Classical NumberField ComplexConjugate
open NumberField
noncomputable section
namespace ConcreteF.CRT

theorem int_depth {k : Type*} [Field k] (w : k) (a : ℤ) :
    (a : RatFunc k) ∈ opSet w (a.natAbs + 1) := by
  cases a with
  | ofNat j =>
    rw [Int.ofNat_eq_natCast,Int.cast_natCast,Int.natAbs_natCast]
    exact opSet_mono _ (Nat.le_succ _) (nat_depth w j)
  | negSucc j =>
    have h : Int.negSucc j = -((j+1 : ℕ) : ℤ) := rfl
    rw [h, Int.cast_neg, Int.cast_natCast, Int.natAbs_neg, Int.natAbs_natCast]
    exact opSet_neg (nat_depth w _)

variable {k V : Type*} [Field k] {n : ℕ} [NeZero n]
    {w : k} (hw : IsPrimitiveRoot w n)

/-- An integral linear combination of 1,w,…,w^(n−1). -/
def archInteger (c : ℕ → ℤ) : 𝓞 k :=
  ∑ j ∈ Finset.range n, (c j : 𝓞 k) * hw.toInteger ^ j

theorem archInteger_eval (c : ℕ → ℤ) :
    algebraMap (𝓞 k) k (archInteger hw c) =
      ∑ j ∈ Finset.range n, (c j : k) * w ^ j := by
  simp only [archInteger,map_sum,map_mul,map_intCast,map_pow]
  rfl

theorem archInteger_small {c : ℕ → ℤ} {B : ℕ} (size : ∀ j, (c j).natAbs ≤ B) :
    RatFunc.C (algebraMap (𝓞 k) k (archInteger hw c)) ∈ opSet w (B + 2*n + 2) := by
  rw [archInteger_eval]
  simp only [map_sum, map_mul, map_intCast, map_pow]
  refine opSet_mono w (d := B+n+1+1+(Finset.range n).card) ?_
    (sum_depth w (B+n+1+1) _ _ ?_)
  · rw [Finset.card_range]; omega
  intro j hj
  have h := size j
  have lt := Finset.mem_range.mp hj
  exact opSet_mul (opSet_mono w (by omega) (int_depth w _))
    (opSet_mono w (by omega) (pow_depth w _))

include hw in
theorem root_norm (v : InfinitePlace k) : ‖v.embedding w‖ = 1 :=
  (hw.map_of_injective v.embedding.injective).norm'_eq_one (NeZero.ne n)

variable [NumberField k] [IsCyclotomicExtension {n} ℚ k]

theorem reduceCoeffs_arch (C : ℕ) (hc : 0 < C) (x : 𝓞 k) (v : InfinitePlace k) :
    ‖v.embedding (algebraMap (𝓞 k) k (reduceCoeffs hw C x))‖ ≤ (n:ℝ)*C := by
  let b := hw.integralPowerBasis
  have dim : b.dim ≤ n := (hw.integralPowerBasis_dim).trans_le (Nat.totient_le n)
  have arg (i : Fin b.dim) : algebraMap (𝓞 k) k (b.basis i) = w ^ i.val := by
    rw [b.basis_eq_pow, map_pow, hw.integralPowerBasis_gen]
    rfl
  change ‖v.embedding (algebraMap (𝓞 k) k
      (∑ i, (digit C (b.basis.repr x i) : 𝓞 k) * b.basis i))‖ ≤ _
  simp only [map_sum,map_mul,map_natCast,arg,map_pow]
  refine (norm_sum_le _ _).trans ?_
  have bound (j : Fin b.dim) :
      ‖(digit C (b.basis.repr x j) : ℂ) * (v.embedding w)^j.val‖ ≤ (C:ℝ) := by
    rw [norm_mul, norm_natCast, norm_pow,root_norm hw,one_pow,mul_one]
    exact Nat.cast_le.mpr (digit_lt hc _).le
  refine (Finset.sum_le_sum fun j _ => bound j).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr dim) (Nat.cast_nonneg _)

include hw in
theorem root_embedding_ext {f g : k →+* ℂ} (e : f w = g w) : f = g := by
  have h : f.toRatAlgHom = g.toRatAlgHom := by
    apply (hw.powerBasis ℚ).algHom_ext
    simpa only [RingHom.toRatAlgHom_apply, hw.powerBasis_gen ℚ] using e
  exact congrArg AlgHom.toRingHom h

include hw in
theorem arch_injective (σ : V → InfinitePlace k) (inj : Function.Injective σ) :
    Function.Injective (fun v => (σ v).embedding w) :=
  fun _ _ h => inj (InfinitePlace.embedding_injective _ (root_embedding_ext hw h))

include hw in
theorem arch_distinct (hn : 2 < n) (u v : InfinitePlace k) :
    u.embedding w ≠ conj (v.embedding w) := by
  intro e
  have h : u.embedding = ComplexEmbedding.conjugate v.embedding :=
    root_embedding_ext hw (e.trans (ComplexEmbedding.conjugate_coe_eq _ _).symm)
  have same : u = v := by
    rw [← InfinitePlace.mk_embedding u, h, InfinitePlace.mk_conjugate_eq,
      InfinitePlace.mk_embedding]
  subst u
  let _ := IsCyclotomicExtension.Rat.isTotallyComplex k hn
  exact (InfinitePlace.isComplex_iff.mp (IsTotallyComplex.isComplex v)) h.symm

variable [Fintype V]
include hw in
theorem arch_approx (hn : 2 < n) (σ : V → InfinitePlace k) (inj : Function.Injective σ)
    (t : V → ℂ) {M : ℕ} (hM : ∀ v, ‖t v‖ ≤ M) :
    ∃ z : 𝓞 k,
      RatFunc.C (algebraMap (𝓞 k) k z) ∈ opSet w (roundingLimit V M + 2*n + 2) ∧
      ∀ v, ‖(σ v).embedding (algebraMap (𝓞 k) k z) - t v‖ ≤ n := by
  have pw (v : V) : ((σ v).embedding w)^n = 1 := by
    rw [← map_pow,hw.pow_eq_one,map_one]
  obtain ⟨c,small,approx⟩ := Fourier_rounding (NeZero.pos n) (arch_injective hw σ inj)
    (fun u v => arch_distinct hw hn (σ u) (σ v)) pw (fun v => root_norm hw (σ v)) hM
  refine ⟨archInteger hw c,archInteger_small hw small,fun v => ?_⟩
  simpa only [archInteger_eval,map_sum,map_mul,map_intCast,map_pow] using approx v

#print axioms arch_approx
#print axioms reduceCoeffs_arch
end ConcreteF.CRT
