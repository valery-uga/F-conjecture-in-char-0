import CRTProduct
import CRTSmall
import Prime

/-!
# Compatible lifts for the finite-ring estimates

The simultaneous lift and each separate lift may use different initial
preimages. The same coefficient bound applies to every one, and all
reductions of integral labels are the canonical ones.
-/
open scoped NumberField Classical
open NumberField RationalSections
open RationalSections.Localization (PrimeOf)
open ConcreteF.Final
noncomputable section
namespace ConcreteF.CRT

section
variable {k V : Type*} [Field k] [NumberField k] [Fintype V]
    {n : ℕ} [NeZero n] [IsCyclotomicExtension {n} ℚ k] {w : k}
    (hw : IsPrimitiveRoot w n) (π : V → PrimeOf k) (m : V → ℕ)

def localLift (v : V) : QuotientLift (𝓞 k) k (R (π v) (m v)) :=
  boundedLift hw (red _ _) (red_surjective _ _) (modulus_pos π m) (modulus_zero_at π m v)

def jointLift (inj : Function.Injective π) :
    QuotientLift (𝓞 k) k ((v : V) → R (π v) (m v)) :=
  boundedLift hw (reduction π m) (reduction_surjective π m inj)
    (modulus_pos π m) (modulus_zero π m)

theorem localLift_small (v : V) :
    (localLift hw π m v).SmallLifts w (liftDepth n (modulus π m)) :=
  boundedLift_small hw (red _ _) (red_surjective _ _) (modulus_pos π m) (modulus_zero_at π m v)

theorem jointLift_small (inj : Function.Injective π) :
    (jointLift hw π m inj).SmallLifts w (liftDepth n (modulus π m)) :=
  boundedLift_small hw (reduction π m) (reduction_surjective π m inj)
    (modulus_pos π m) (modulus_zero π m)

theorem joint_sec (inj : Function.Injective π) (t : (v : V) → R (π v) (m v)) (v : V) :
    red (π v) (m v) ((jointLift hw π m inj).lift t) = t v :=
  congrFun ((jointLift hw π m inj).sec t) v

theorem same_emb (inj : Function.Injective π) (v : V) :
    (localLift hw π m v).emb = (jointLift hw π m inj).emb := rfl

theorem same_red (inj : Function.Injective π) (v : V) (x : 𝓞 k) :
    (localLift hw π m v).red x = (jointLift hw π m inj).red x v := rfl

include hw in
theorem small_representative (inj : Function.Injective π)
    (t : (v : V) → R (π v) (m v)) :
    ∃ x : 𝓞 k, (∀ v, red (π v) (m v) x = t v) ∧
      RatFunc.C (algebraMap (𝓞 k) k x) ∈ opSet w (liftDepth n (modulus π m)) :=
  ⟨(jointLift hw π m inj).lift t, joint_sec hw π m inj t,
    jointLift_small hw π m inj t⟩
end

section
variable {V : Type*} [Fintype V] {p : ℕ}

/-- Combined statement for the field of the construction. The choices
of depth impose no condition on the supplied primitive root. -/
theorem cyclotomic_lifts (hp : p.Prime) {w : OneField.field p}
    (hw : IsPrimitiveRoot w (3*p))
    (π : V → PrimeOf (OneField.field p)) (m : V → ℕ) (inj : Function.Injective π) :
    ∃ (L : ∀ v, QuotientLift (𝓞 (OneField.field p)) (OneField.field p) (R (π v) (m v)))
      (G : QuotientLift (𝓞 (OneField.field p)) (OneField.field p) ((v : V) → R (π v) (m v))),
     G.emb = algebraMap (𝓞 (OneField.field p)) (OneField.field p) ∧
     G.red = reduction π m ∧
     (∀ v, (L v).emb = G.emb) ∧ (∀ v x, (L v).red x = G.red x v) ∧
     G.SmallLifts w (liftDepth (3*p) (modulus π m)) ∧
     ∀ v, (L v).SmallLifts w (liftDepth (3*p) (modulus π m)) := by
  have hn : 0 < 3*p := Nat.mul_pos (by decide) hp.pos
  let _ : NeZero (3*p) := ⟨hn.ne'⟩
  let _ : NeZero ((3*p : ℕ) : ℚ) := ⟨Nat.cast_ne_zero.mpr hn.ne'⟩
  let _ : IsCyclotomicExtension {3*p} ℚ (OneField.field p) :=
    CyclotomicField.isCyclotomicExtension (3*p) ℚ
  exact ⟨localLift hw π m, jointLift hw π m inj, rfl, rfl, same_emb hw π m inj,
    same_red hw π m inj, jointLift_small hw π m inj, localLift_small hw π m⟩

theorem cyclotomic_rate (hp : p.Prime) (P : PrimeOf (OneField.field p))
    (m : ℕ) [NeZero m] :
    nonunitRate (R P m) ≤ (p : ℝ)⁻¹ := by
  obtain ⟨_,w,hw⟩ := OneField.roots hp
  exact rate_bound P m hp hw

set_option exponentiation.threshold 2048 in
theorem primeP_large_1200 : 2^1200 ≤ primeP := by decide +kernel

theorem primeP_rate (P : PrimeOf (OneField.field primeP)) (m : ℕ) [NeZero m] :
    nonunitRate (R P m) ≤ ((2:ℝ)^1200)⁻¹ := by
  have h : (2 : ℝ)^1200 ≤ (primeP : ℝ) := by exact_mod_cast primeP_large_1200
  exact (cyclotomic_rate primeP_prime P m).trans (inv_anti₀ (by positivity) h)

end

#print axioms joint_sec
#print axioms cyclotomic_lifts
#print axioms cyclotomic_rate
#print axioms primeP_rate
end ConcreteF.CRT
