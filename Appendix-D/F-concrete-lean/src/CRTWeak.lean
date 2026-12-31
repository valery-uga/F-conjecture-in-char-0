import CRTApprox
import MarksClear
import Family

/-!
# A closed finite weak approximation bound for the field of the family

The finite list of inputs fixes each integer in the construction, including
the common positive clearing denominator in the rational power basis.
The theorem also allows genuinely complex targets, without a choice of
preimages of those targets in the number field.
-/
open scoped Classical NumberField
open NumberField RationalSections
open RationalSections.Localization (PrimeOf placeNorm)
noncomputable section
namespace ConcreteF.CRT

variable {k V A : Type*} [Field k] [NumberField k] [Fintype V] [Fintype A]

def targetDen (b : PowerBasis ℚ k) (u : V → k) :=
  ∏ v, ∏ i, (b.basis.repr (u v) i).den

theorem targetDen_pos (b : PowerBasis ℚ k) (u : V → k) :
    0 < targetDen b u :=
  Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => Rat.den_pos _

theorem targetDen_dvd (b : PowerBasis ℚ k) (u : V → k) (v : V) (i : Fin b.dim) :
    (b.basis.repr (u v) i).den ∣ targetDen b u := by
  exact dvd_trans (Finset.dvd_prod_of_mem (fun j => (b.basis.repr (u v) j).den)
    (Finset.mem_univ i)) (Finset.dvd_prod_of_mem
      (fun t => ∏ j, (b.basis.repr (u t) j).den) (Finset.mem_univ v))

def targetSize (t : A → ℂ) : ℕ := Finset.univ.sup fun v => ⌈‖t v‖⌉₊

theorem targetSize_bound (t : A → ℂ) (v : A) :
    ‖t v‖ ≤ (targetSize t : ℝ) :=
  (Nat.le_ceil _).trans (Nat.cast_le.mpr
    (Finset.le_sup (f := fun s => ⌈‖t s‖⌉₊) (Finset.mem_univ v)))

def targetPrec (η : A → ℝ) : ℕ := (Finset.univ.sup fun v => ⌈(η v)⁻¹⌉₊) + 1

theorem targetPrec_pos (η : A → ℝ) : 0 < targetPrec η := Nat.succ_pos _

theorem targetPrec_lt (η : A → ℝ) (hη : ∀ v, 0 < η v) (v : A) :
    (targetPrec η : ℝ)⁻¹ < η v := by
  have le : (η v)⁻¹ ≤ ((Finset.univ.sup fun t => ⌈(η t)⁻¹⌉₊ : ℕ) : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr
      (Finset.le_sup (f := fun s => ⌈(η s)⁻¹⌉₊) (Finset.mem_univ v)))
  have strict : (η v)⁻¹ < (targetPrec η : ℝ) := by
    rw [targetPrec,Nat.cast_add,Nat.cast_one]
    exact le.trans_lt (lt_add_one _)
  exact lt_of_lt_of_eq
    ((inv_lt_inv₀ (Nat.cast_pos.mpr (targetPrec_pos η)) (inv_pos.mpr (hη v))).mpr strict)
      (inv_inv _)

section
variable {n : ℕ} [NeZero n] [IsCyclotomicExtension {n} ℚ k] {w : k}

theorem targetDen_clears (hw : IsPrimitiveRoot w n) (u : V → k) (v : V) :
    ∃ y : 𝓞 k, algebraMap (𝓞 k) k y = (targetDen (hw.powerBasis ℚ) u : k) * u v := by
  let b := hw.powerBasis ℚ
  let H := targetDen b u
  let q := b.basis.repr (u v)
  refine ⟨∑ i : Fin b.dim, (clearedCoord H (q i) : 𝓞 k) * hw.toInteger ^ i.val, ?_⟩
  calc
    _ = ∑ i : Fin b.dim, (H:k) * (q i • b.basis i) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have e := congrArg (algebraMap ℚ k) (clearedCoord_eq (targetDen_dvd b u v i))
      change algebraMap ℚ k (clearedCoord H (q i) : ℚ) =
        algebraMap ℚ k ((H:ℚ) * q i) at e
      rw [map_intCast,map_mul,map_natCast] at e
      rw [map_mul, map_intCast, map_pow, e, Algebra.smul_def, mul_assoc, b.basis_eq_pow]
      have e' : b.gen = w := hw.powerBasis_gen ℚ
      rw [e']
      rfl
    _ = _ := by
      rw [← Finset.mul_sum]
      exact congrArg ((H:k) * ·) (b.basis.sum_repr (u v))

def targetBound (hw : IsPrimitiveRoot w n)
    (π : V → PrimeOf k) (u : V → k) (ε : V → ℝ)
    (t : A → ℂ) (η : A → ℝ) (J : ℕ) : ℕ :=
  requestBound A π ε n (targetDen (hw.powerBasis ℚ) u) J (targetSize t) (targetPrec η)

theorem weak_avoid (hn : 2 < n) (hw : IsPrimitiveRoot w n)
    (π : V → PrimeOf k) (inj : Function.Injective π)
    (u : V → k) (ε : V → ℝ) (pos : ∀ v, 0 < ε v)
    (σ : A → InfinitePlace k) (distinct : Function.Injective σ)
    (t : A → ℂ) (η : A → ℝ) (hη : ∀ v, 0 < η v)
    (F : Finset k) {J : ℕ} (budget : F.card ≤ J) :
    ∃ x : k, x ∉ F ∧ RatFunc.C x ∈ opSet w (targetBound hw π u ε t η J) ∧
      (∀ v, placeNorm (.inr (π v)) (x - u v) < ε v) ∧
      ∀ v, ‖(σ v).embedding x - t v‖ < η v := by
  obtain ⟨x,hx,small,fin,arch⟩ := quantitative_weak hn hw π inj u (targetDen_pos _ _)
    (targetDen_clears hw u) ε pos σ distinct t (targetSize_bound t) (targetPrec_pos η) F budget
  exact ⟨x,hx,small,fin,fun v => (arch v).trans (targetPrec_lt η hη v)⟩

end

section
private theorem order_pos : 0 < 3*primeP := Nat.mul_pos (by decide) primeP_prime.pos
private local instance n_nezero : NeZero (3*primeP) := ⟨order_pos.ne'⟩
private local instance n_rat : NeZero ((3*primeP:ℕ):ℚ) := ⟨Nat.cast_ne_zero.mpr order_pos.ne'⟩
private local instance cext : IsCyclotomicExtension {3*primeP} ℚ Ground :=
  CyclotomicField.isCyclotomicExtension (3*primeP) ℚ

def groundBound (π : V → PrimeOf Ground) (u : V → Ground) (ε : V → ℝ)
    (t : A → ℂ) (η : A → ℝ) (J : ℕ) :=
  targetBound omegaK_primitive π u ε t η J

theorem weak_ground (π : V → PrimeOf Ground) (inj : Function.Injective π)
    (u : V → Ground) (ε : V → ℝ) (pos : ∀ v, 0 < ε v)
    (σ : A → InfinitePlace Ground) (distinct : Function.Injective σ)
    (t : A → ℂ) (η : A → ℝ) (hη : ∀ v, 0 < η v)
    (F : Finset Ground) {J : ℕ} (budget : F.card ≤ J) :
    ∃ x : Ground, x ∉ F ∧ RatFunc.C x ∈ opSet omegaK (groundBound π u ε t η J) ∧
      (∀ v, placeNorm (.inr (π v)) (x - u v) < ε v) ∧
      ∀ v, ‖(σ v).embedding x - t v‖ < η v := by
  have gt : 2 < 3 * primeP := by have := primeP_prime.pos; omega
  exact weak_avoid gt omegaK_primitive π inj u ε pos σ distinct t η hη F budget

end
#print axioms targetDen_clears
#print axioms weak_avoid
#print axioms weak_ground
end ConcreteF.CRT
