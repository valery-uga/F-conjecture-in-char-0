import CRTDepth

/-!
# Real power coordinates for the finite-adelic lattice

The same ordered powers of omegaK form the rational basis of the field
and an integral basis of its ring of integers. Thus each coefficient of an
algebraic integer is an integer, and any list of integral coordinates occurs.
-/

open scoped Classical NumberField
open NumberField RationalSections
noncomputable section
namespace ConcreteF.CRT.Lattice
set_option exponentiation.threshold 2048
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.dimD

private theorem order_pos : 0 < 3*primeP := Nat.mul_pos (by decide) primeP_prime.pos
private local instance n_nezero : NeZero (3*primeP) := ⟨order_pos.ne'⟩
private local instance n_rat : NeZero ((3*primeP:ℕ):ℚ) := ⟨Nat.cast_ne_zero.mpr order_pos.ne'⟩
private local instance cext : IsCyclotomicExtension {3*primeP} ℚ Ground :=
  CyclotomicField.isCyclotomicExtension (3*primeP) ℚ

abbrev Arch := Fin dimD → ℝ

def qBasis : Module.Basis (Fin dimD) ℚ Ground :=
  (omegaK_primitive.powerBasis ℚ).basis.reindex
    (finCongr ((omegaK_primitive.powerBasis ℚ).finrank.symm.trans ground_dim))

def zBasis : Module.Basis (Fin dimD) ℤ (𝓞 Ground) :=
  omegaK_primitive.integralPowerBasis.basis.reindex
    (finCongr (omegaK_primitive.integralPowerBasis.finrank.symm.trans
      ((RingOfIntegers.rank Ground).trans ground_dim)))

theorem qBasis_apply (i : Fin dimD) : qBasis i = omegaK ^ i.val := by
  rw [qBasis,Module.Basis.reindex_apply,PowerBasis.basis_eq_pow,omegaK_primitive.powerBasis_gen ℚ]
  rfl

theorem zBasis_apply (i : Fin dimD) :
    algebraMap (𝓞 Ground) Ground (zBasis i) = qBasis i := by
  rw [zBasis,Module.Basis.reindex_apply,PowerBasis.basis_eq_pow,map_pow,
    omegaK_primitive.integralPowerBasis_gen,qBasis_apply]
  rfl

def coordinates (x : Ground) : Arch := fun i => (qBasis.equivFun x i : ℝ)

theorem coordinates_inj : Function.Injective coordinates := by
  intro x y e
  apply qBasis.equivFun.injective
  exact funext fun i => Rat.cast_injective (congrFun e i)

theorem coordinates_add (x y : Ground) (i : Fin dimD) :
    coordinates (x+y) i = coordinates x i + coordinates y i := by
  simp only [coordinates,map_add,Pi.add_apply,Rat.cast_add]

theorem coordinates_sub (x y : Ground) (i : Fin dimD) :
    coordinates (x-y) i = coordinates x i - coordinates y i := by
  simp only [coordinates,map_sub,Pi.sub_apply,Rat.cast_sub]

theorem coordinates_nat (m : ℕ) (x : Ground) (i : Fin dimD) :
    coordinates ((m:Ground)*x) i = (m:ℝ) * coordinates x i := by
  rw [← nsmul_eq_mul, coordinates, map_nsmul, Pi.smul_apply, nsmul_eq_mul,
    Rat.cast_mul,Rat.cast_natCast]
  rfl

def pack (u : Fin dimD → ℤ) : 𝓞 Ground := zBasis.equivFun.symm u

theorem pack_eq (u : Fin dimD → ℤ) :
    algebraMap (𝓞 Ground) Ground (pack u) = ∑ i, (u i : Ground) * omegaK ^ i.val := by
  rw [pack,Module.Basis.equivFun_symm_apply,map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [zsmul_eq_mul,map_mul,map_intCast,zBasis_apply,qBasis_apply]

theorem coordinates_pack (u : Fin dimD → ℤ) (i : Fin dimD) :
    coordinates (algebraMap (𝓞 Ground) Ground (pack u)) i = (u i : ℝ) := by
  have eq : algebraMap (𝓞 Ground) Ground (pack u) =
      qBasis.equivFun.symm (fun j => (u j : ℚ)) := by
    rw [pack_eq, Module.Basis.equivFun_symm_apply]
    exact Finset.sum_congr rfl fun j _ => by
      rw [Algebra.smul_def, map_intCast, qBasis_apply]
  rw [coordinates,eq,LinearEquiv.apply_symm_apply,Rat.cast_intCast]

theorem coordinates_integer (x : 𝓞 Ground) (i : Fin dimD) :
    coordinates (algebraMap (𝓞 Ground) Ground x) i = (zBasis.equivFun x i : ℝ) := by
  have h := coordinates_pack (zBasis.equivFun x) i
  rw [pack, LinearEquiv.symm_apply_apply] at h
  exact h

theorem small_vector {d : ℕ} (u : Fin d → ℤ) (B : ℕ)
    (lim : ∀ i, (u i).natAbs ≤ B) :
    RatFunc.C (∑ i : Fin d, (u i : Ground) * omegaK ^ i.val) ∈ opSet omegaK (B+2*d+2) := by
  rw [map_sum]
  refine opSet_mono omegaK
    (show B+d+2+(Finset.univ : Finset (Fin d)).card ≤ B+2*d+2 by
      rw [Finset.card_univ,Fintype.card_fin]; omega)
    (sum_depth _ (B+d+2) _ _ ?_)
  intro i _
  rw [map_mul,map_pow,map_intCast]
  have hi := lim i
  exact opSet_mul (opSet_mono _ (by omega) (int_depth _ _)) (opSet_mono _ (by omega) (pow_depth _ _))

private theorem small_of_eq_sum {d : ℕ} (u : Fin d → ℤ) (B : ℕ)
    (lim : ∀ i, (u i).natAbs ≤ B)
    (x : 𝓞 Ground) (eq : algebraMap (𝓞 Ground) Ground x =
      ∑ i : Fin d, (u i : Ground) * omegaK ^ i.val) :
    RatFunc.C (algebraMap (𝓞 Ground) Ground x) ∈ opSet omegaK (B+2*d+2) := by
  rw [eq]
  exact small_vector u B lim

theorem small_integer (x : 𝓞 Ground) (B : ℕ)
    (small : ∀ i, |coordinates (algebraMap (𝓞 Ground) Ground x) i| ≤ (B:ℝ)) :
    RatFunc.C (algebraMap (𝓞 Ground) Ground x) ∈ opSet omegaK (B+2*dimD+2) := by
  let u := zBasis.equivFun x
  have lim (i : Fin dimD) : (u i).natAbs ≤ B := by
    refine (Nat.cast_le (α := ℝ)).mp ?_
    rw [Nat.cast_natAbs,Int.cast_abs]
    have edge := small i
    rw [coordinates_integer] at edge
    exact edge
  have e : x = pack u := (zBasis.equivFun.symm_apply_apply x).symm
  have eq := (congrArg (algebraMap (𝓞 Ground) Ground) e).trans (pack_eq u)
  exact @small_of_eq_sum dimD u B lim x eq

#print axioms coordinates_integer
#print axioms small_integer
end ConcreteF.CRT.Lattice
