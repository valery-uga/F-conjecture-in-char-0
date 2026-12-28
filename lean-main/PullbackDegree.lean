import FullProof

/-!
# The degree of a system of sections on the parameter line

The geometric input to the calculation is a tuple of sections of O(d), with
no common zero, which agrees projectively with the differences at general
parameters. The calculation allows zeros of individual coordinates, poles
of the labels, constant maps and arbitrary embeddings of the ground field.
-/

open Filter Polynomial
open scoped Classical
open RationalSections.LabelHeight RationalSections.Configuration

namespace ZeroMain

variable {K L A I : Type*} [Field K] [Field L]

/-- Over an algebraically closed field it suffices to test the affine
base locus at the points of the field itself. -/
theorem span_of_free [IsAlgClosed L] (P : I → L[X])
    (free : ∀ r : L, ∃ i, (P i).eval r ≠ 0) :
    Ideal.span (Set.range P) = ⊤ := by
  let J := Ideal.span (Set.range P)
  let g := Submodule.IsPrincipal.generator J
  apply J.eq_top_of_isUnit_mem (Submodule.IsPrincipal.generator_mem J)
  apply Polynomial.isUnit_iff_degree_eq_zero.mpr
  by_contra hn
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_root g hn
  obtain ⟨i,hi⟩ := free r
  have dv : g ∣ P i :=
    (Submodule.IsPrincipal.mem_iff_generator_dvd J).mp Ideal.mem_span_range_self
  obtain ⟨q,hq⟩ := dv
  exact hi (by rw [hq,eval_mul,show g.eval r = 0 from hr,zero_mul])

/-- Generic proportionality determines the degree of a base-point-free
system on the entire projective line. The scalar may depend on the point.
We compare the mixed minors with a primitive tuple over the ground field. -/
theorem degree_from_values [Finite I] [IsAlgClosed L] [Infinite L]
    (σ : K →+* L) (y : I → RatFunc K) {d : ℕ} (P : I → L[X])
    (bound : ∀ i, (P i).natDegree ≤ d) (top : ∃ i, (P i).coeff d ≠ 0)
    (free : ∀ r : L, ∃ i, (P i).eval r ≠ 0)
    (generic : ∀ᶠ r in cofinite, ∃ b : L, ∀ i, (P i).eval r = b * atParameter σ r (y i)) :
    d = degreeOf y := by
  have hy : y ≠ 0 := by
    obtain ⟨r,b,h⟩ := generic.exists
    obtain ⟨i,hi⟩ := free r
    intro hz
    exact hi (by rw [h,hz,Pi.zero_apply]; simp [atParameter])
  let v (i : I) := liftP L (P i)
  have hv : v ≠ 0 := by
    obtain ⟨i,hi⟩ := top
    intro hz
    exact RatFunc.algebraMap_ne_zero (show P i ≠ 0 by
      intro h
      exact hi (by rw [h,coeff_zero])) (congrFun hz i)
  have prim : PrimitiveTuple v d 1 P :=
    ⟨one_ne_zero,fun i => (one_mul (v i)).symm,bound,top,span_of_free P free⟩
  obtain ⟨a,Q,hQ⟩ := exists_primitive y hy
  rw [← degreeOf_primitive prim,← degreeOf_map σ y]
  have mapped : (fun i => mapRatFunc σ (y i)) ≠ 0 := by
    intro h
    exact hy (funext fun i => (mapRatFunc σ).injective
      ((congrFun h i).trans (map_zero _).symm))
  apply degree_proportional hv mapped
  intro i j
  have mixed : P i * (Q j).map σ = P j * (Q i).map σ := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply frequently_cofinite_mem_iff_infinite.mp
    apply Eventually.frequently
    filter_upwards [generic,atParameter_mul σ a (y i),atParameter_mul σ a (y j)]
      with r h hi hj
    obtain ⟨b,hb⟩ := h
    simp only [eval_mul,eval_map,hb,← atParameter_lift,hQ.eqn,hi,hj]
    ring
  have e := congrArg (liftP L) mixed
  simp only [map_mul,(primitive_map hQ σ).eqn] at e
  apply mul_left_cancel₀ (primitive_map hQ σ).nz
  simpa only [v,mul_left_comm (mapRatFunc σ a)] using e

/-- The degree of the pulled-back cotangent line is the height of the
retained list. The top coefficient condition is freeness at infinity. -/
theorem degree_from_sections [IsAlgClosed L] [Infinite L] (σ : K →+* L)
    (x : A → RatFunc K) (T : Finset A) {d : ℕ} (P : (↥T × ↥T) → L[X])
    (bound : ∀ i, (P i).natDegree ≤ d) (top : ∃ i, (P i).coeff d ≠ 0)
    (free : ∀ r : L, ∃ i, (P i).eval r ≠ 0)
    (generic : ∀ᶠ r in cofinite, ∃ b : L, ∀ i : ↥T × ↥T, (P i).eval r =
      b * (atParameter σ r (x i.1.val) - atParameter σ r (x i.2.val))) :
    (d : ℝ) = H (T.image x) := by
  rw [H,← degreeOf_differences_eq_height T x]
  apply congrArg Nat.cast
  apply degree_from_values σ _ P bound top free
  have sub : ∀ᶠ r in cofinite, ∀ i : ↥T × ↥T,
      atParameter σ r (x i.1.val - x i.2.val) =
        atParameter σ r (x i.1.val) - atParameter σ r (x i.2.val) :=
    eventually_all.mpr fun i => atParameter_sub σ _ _
  filter_upwards [generic,sub] with r h hs
  obtain ⟨b,hb⟩ := h
  exact ⟨b,fun i => (hb i).trans (congrArg (b * ·) (hs i).symm)⟩

#print axioms degree_from_sections

end ZeroMain
