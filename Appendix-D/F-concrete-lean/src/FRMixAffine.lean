import FRAvg

/-!
# Pairwise independence of affine evaluations over a finite commutative ring

At inputs with unit difference the map (b,r) ↦ (b+rs,b+rt) is a
permutation of the ring squared. The exceptional input pairs have exactly
the nonunit proportion. No assumption on the depth of the quotient occurs.
-/

open scoped Classical BigOperators
noncomputable section
namespace ConcreteF.Final

variable {R : Type*} [CommRing R]

theorem affine_inj {s t : R} (h : IsUnit (s - t)) :
    Function.Injective (fun z : R × R => (z.1 + z.2*s, z.1 + z.2*t)) := by
  rintro ⟨b,r⟩ ⟨d,u⟩ eq
  have e : b + r*s = d + u*s := congrArg Prod.fst eq
  have e' : b + r*t = d + u*t := congrArg Prod.snd eq
  have ru : r = u := by
    apply h.mul_left_inj.mp
    calc
      r * (s-t) = (b + r*s) - (b + r*t) := by ring
      _ = (d + u*s) - (d + u*t) := by rw [e,e']
      _ = u * (s-t) := by ring
  subst u
  exact Prod.ext (add_right_cancel e) rfl

variable [Fintype R]

theorem affine_average (g : R × R → ℝ) {s t : R} (h : IsUnit (s - t)) :
    (𝔼 z : R × R, g (z.1 + z.2*s, z.1 + z.2*t)) = 𝔼 z, g z :=
  expect_eq_of_injective _ (affine_inj h) g

theorem affine_pair (f g : R → ℝ) {s t : R} (h : IsUnit (s-t)) :
    (𝔼 b : R, 𝔼 r : R, f (b+r*s) * g (b+r*t)) = (𝔼 x, f x) * (𝔼 y, g y) := by
  rw [← expect_prod', Fintype.expect_mul_expect, ← expect_prod']
  exact affine_average (fun z => f z.1 * g z.2) h

theorem affine_mean (f : R → ℝ) (s : R) :
    (𝔼 b : R, 𝔼 r : R, f (b+r*s)) = 𝔼 x, f x := by
  rw [expect_swap]
  have perm (r : R) : (𝔼 b : R, f (b+r*s)) = 𝔼 x, f x :=
    Fintype.expect_equiv (Equiv.addRight (r*s)) _ f (fun _ => rfl)
  simp only [perm, Fintype.expect_const]

theorem nonunit_pair :
    (𝔼 s : R, 𝔼 t : R, flag (¬IsUnit (s-t))) = nonunitRate R := by
  have per (s : R) : (𝔼 t : R, flag (¬IsUnit (s-t))) = nonunitRate R :=
    Fintype.expect_equiv (Equiv.subLeft s) _ (fun t => flag (¬IsUnit t)) (fun _ => rfl)
  simp only [per, Fintype.expect_const]

section
variable {A B : Type*} [Fintype A] [Fintype B]

/-- A second moment expanded into a pair of expectations. -/
theorem expect_sq_expand (f : A → B → ℝ) :
    (𝔼 a, (𝔼 b, f a b)^2) = 𝔼 b, 𝔼 c, 𝔼 a, f a b * f a c := by
  simp only [sq, Fintype.expect_mul_expect]
  rw [Finset.expect_comm (f := fun a b => 𝔼 c, f a b * f a c)]
  exact Finset.expect_congr rfl (fun _ _ => Finset.expect_comm ..)

theorem expect_variance [Nonempty A] (f : A → ℝ) (μ : ℝ) (mean : (𝔼 a, f a) = μ) :
    (𝔼 a, (f a - μ)^2) = (𝔼 a, (f a)^2) - μ^2 := by
  have e (a : A) : (f a - μ)^2 = (f a)^2 - 2*μ*f a + μ^2 := by ring
  simp only [e, Finset.expect_add_distrib, Finset.expect_sub_distrib, Fintype.expect_const,
    ← Finset.mul_expect, mean]
  ring

/-- One-sided finite second-moment bound in the normalization of Note T. -/
theorem expect_tail_of_variance (f : A → ℝ) {μ h e : ℝ}
    (ph : 0 < h) (lb : h^2 ≤ μ) (var : (𝔼 a, (f a - μ)^2) ≤ e) :
    prob (fun a => f a < h^2 / 2) ≤ 4 * e / h^4 := by
  have point (a : A) : flag (f a < h^2/2) * h^4 ≤ 4 * (f a - μ)^2 := by
    by_cases small : f a < h^2/2
    · rw [flag_true small, one_mul]
      have step : h^2/2 ≤ μ - f a := by linarith only [small,lb]
      have sq := pow_le_pow_left₀ (by positivity : 0 ≤ h^2/2) step 2
      nlinarith only [sq]
    · rw [flag_false small, zero_mul]
      positivity
  rw [le_div_iff₀ (by positivity : 0 < h^4), prob, Finset.expect_mul]
  refine le_trans (expect_mono point) ?_
  rw [← Finset.mul_expect]
  exact mul_le_mul_of_nonneg_left var (by norm_num)

end
#print axioms affine_pair
#print axioms expect_tail_of_variance
end ConcreteF.Final
