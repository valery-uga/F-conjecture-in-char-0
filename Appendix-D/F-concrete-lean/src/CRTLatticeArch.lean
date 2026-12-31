import CRTLatticeSupport

/-!
# Power coordinates and the product of the complex embeddings

The map sends a real coefficient vector to simultaneous evaluations of its
polynomial at the chosen complex roots. A right inverse is constructed
explicitly from conjugate-paired Fourier coefficients and integer reduction
of powers. Equality of dimensions gives the inverse on the other side.
-/
open scoped Classical NumberField ComplexConjugate
open NumberField RationalSections
noncomputable section
namespace ConcreteF.CRT.Lattice
set_option exponentiation.threshold 2048
set_option maxRecDepth 3900
set_option maxHeartbeats 460000
attribute [local irreducible] ConcreteF.dimD ConcreteF.primeP

private theorem order_large : 2 < 3*primeP :=
  by have := primeP_prime.pos; omega
private theorem order_pos : 0 < 3*primeP := Nat.mul_pos (by decide) primeP_prime.pos
private local instance n_nezero : NeZero (3*primeP) := ⟨order_pos.ne'⟩
private local instance n_rat : NeZero ((3*primeP:ℕ):ℚ) := ⟨Nat.cast_ne_zero.mpr order_pos.ne'⟩
private local instance cext : IsCyclotomicExtension {3*primeP} ℚ Ground :=
  CyclotomicField.isCyclotomicExtension (3*primeP) ℚ

abbrev ComplexArch := InfinitePlace Ground → ℂ

def phases (v : InfinitePlace Ground) := v.embedding omegaK

theorem phases_norm (v) : ‖phases v‖ = 1 := root_norm omegaK_primitive v

theorem phases_distinct (v u) : phases v ≠ conj (phases u) :=
  arch_distinct omegaK_primitive order_large v u

theorem phases_injective : Function.Injective phases :=
  arch_injective omegaK_primitive id Function.injective_id

theorem phases_root (v) : phases v ^ (3*primeP) = 1 := by
  rw [phases,← map_pow, omegaK_primitive.pow_eq_one,map_one]

theorem count_complex : 2 * Fintype.card (InfinitePlace Ground) = dimD := by
  have zero := IsCyclotomicExtension.Rat.nrRealPlaces_eq_zero Ground order_large
  rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, zero, zero_add]
  have rank := InfinitePlace.card_add_two_mul_card_eq_rank Ground
  rw [zero,zero_add] at rank
  exact rank.trans ground_dim

theorem arch_same_dim : Module.finrank ℝ Arch = Module.finrank ℝ ComplexArch := by
  rw [Module.finrank_pi, Fintype.card_fin, Module.finrank_pi_fintype]
  simp only [Complex.finrank_real_complex, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [Nat.mul_comm, count_complex]

private def powerLinear {d : ℕ} {A : Type*} (ζ : A → ℂ) :
    (Fin d → ℝ) →ₗ[ℝ] (A → ℂ) where
  toFun u v := ∑ i : Fin d, (u i : ℂ) * ζ v ^ i.val
  map_add' x y := by
    funext v
    simp only [Pi.add_apply, Complex.ofReal_add, add_mul, Finset.sum_add_distrib]
  map_smul' r x := by
    funext v
    simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.real_smul,
      Finset.mul_sum, mul_assoc, RingHom.id_apply]

def archMap : Arch →ₗ[ℝ] ComplexArch := powerLinear (d := dimD) phases

theorem archMap_apply (x : Arch) (v : InfinitePlace Ground) :
    archMap x v = ∑ i : Fin dimD, (x i : ℂ) * phases v ^ i.val := rfl

theorem archMap_coordinates (x : Ground) (v : InfinitePlace Ground) :
    archMap (coordinates x) v = v.embedding x := by
  have eq : x = ∑ i, qBasis.repr x i • qBasis i := (qBasis.sum_repr x).symm
  conv_rhs => rw [eq,map_sum]
  rw [archMap_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have act : qBasis.repr x i • qBasis i =
      algebraMap ℚ Ground (qBasis.repr x i) * qBasis i := Algebra.smul_def _ _
  rw [coordinates,Module.Basis.equivFun_apply,Complex.ofReal_ratCast,act,
    map_mul,qBasis_apply,map_pow]
  change _ = v.embedding ((qBasis.repr x i : ℚ) : Ground) * _
  rw [map_ratCast]
  rfl

private theorem dim_pos : 0 < dimD := by
  rw [← ground_dim]
  exact Module.finrank_pos

theorem reduction_ground : Budget.Reduction omegaK dimD := by
  have p : 3 < primeP := (show 3 < 2^816 by decide +kernel).trans primeP_large
  unfold dimD
  refine ⟨?_,Budget.last_power p primeP_mod_three omegaK_primitive⟩
  omega

private theorem power_columns (j : ℕ) :
    Budget.Span omegaK dimD ((dimD*dimD)^j) (omegaK^j) := by
  have h := (Budget.Span.one (w := omegaK) dim_pos).mul_pow reduction_ground j
  rw [one_mul,mul_one] at h
  exact h

def powerColumn (j : ℕ) : Fin dimD → ℤ := (power_columns j).choose

theorem column_spec (v : InfinitePlace Ground) (j : ℕ) :
    (∑ i, (powerColumn j i : ℂ) * phases v ^ i.val) = phases v ^ j := by
  have h := congrArg v.embedding (power_columns j).choose_spec.2
  simp only [map_pow, map_sum, map_mul, map_intCast] at h
  exact h.symm

-- Store the exponent with its equality so the kernel never needs to
-- evaluate this large power while checking definitional equalities.
private opaque lockExponent (n : ℕ) : {m : ℕ // m = n} := ⟨n,rfl⟩
def boundExponent := (lockExponent (3*primeP)).val
theorem boundExponent_eq : boundExponent = 3*primeP := (lockExponent _).property
def columnMax := (dimD*dimD)^boundExponent

theorem column_bound (i : Fin dimD) {j : ℕ} (hj : j ∈ Finset.range (3*primeP)) :
    |(powerColumn j i : ℝ)| ≤ columnMax := by
  rw [← Int.cast_abs,← Nat.cast_natAbs]
  exact Nat.cast_le.mpr (((power_columns j).choose_spec.1 i).trans
    (Nat.pow_le_pow_right (Nat.mul_pos dim_pos dim_pos) ((Finset.mem_range.mp hj).le.trans_eq boundExponent_eq.symm)))

def interpolate (z : ComplexArch) (i : Fin dimD) : ℝ :=
  ∑ j ∈ Finset.range (3*primeP), fourierCoeffs (3*primeP) phases z j * powerColumn j i

theorem archMap_interpolate (z : ComplexArch) : archMap (interpolate z) = z := by
  funext v
  rw [archMap_apply]
  simp only [interpolate,Complex.ofReal_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Eq.trans ?_ (fourierCoeffs_value order_pos phases_injective phases_distinct phases_root z v)
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [Complex.ofReal_mul,Complex.ofReal_intCast, mul_assoc, ← Finset.mul_sum]
  rw [column_spec]

theorem archMap_bijective : Function.Bijective archMap := by
  have s : Function.Surjective archMap := fun z => ⟨interpolate z, archMap_interpolate z⟩
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank arch_same_dim).mpr s,s⟩

/-- The explicit change between real power coordinates and complex coordinates. -/
def archEquiv : Arch ≃L[ℝ] ComplexArch :=
  (LinearEquiv.ofBijective archMap archMap_bijective).toContinuousLinearEquiv

theorem archEquiv_apply (x : Arch) : archEquiv x = archMap x := rfl

theorem archEquiv_symm (z : ComplexArch) : archEquiv.symm z = interpolate z :=
  archEquiv.injective ((archEquiv.apply_symm_apply z).trans (archMap_interpolate z).symm)

theorem archEquiv_coordinates (x : Ground) (v : InfinitePlace Ground) :
    archEquiv (coordinates x) v = v.embedding x := archMap_coordinates _ _

#print axioms archEquiv
#print axioms archEquiv_coordinates
#print axioms archEquiv_symm
end ConcreteF.CRT.Lattice
