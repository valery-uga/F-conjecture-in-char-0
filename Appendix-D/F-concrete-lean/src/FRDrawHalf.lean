import FRDrawRetention

/-!
# Conditioning on retention

The bound below sums over all ordered triples, including degeneracies.
It is deliberately uniform in the ring. Sizes of the residue fields in
this argument make the loss from this rough count negligible.
-/
open scoped Classical Matrix BigOperators
open RationalSections.Rooted RationalSections.Blocks.IntegralHesse
noncomputable section
namespace ConcreteF.Final
namespace Chart

theorem union_prob {A I : Type*} [Fintype A] [Fintype I] (E : A → Prop) (P : I → A → Prop)
    (cover : ∀ a, E a → ∃ i, P i a) {b : ℝ} (bound : ∀ i, prob (P i) ≤ b) :
    prob E ≤ Fintype.card I * b := by
  calc
    _ ≤ 𝔼 a, ∑ i, flag (P i a) := by
      apply expect_mono
      intro a
      by_cases e : E a
      · obtain ⟨i,h⟩ := cover a e
        refine (flag_mono (Q := P i a) (fun _ => h)).trans ?_
        exact Finset.single_le_sum (f := fun j => flag (P j a))
          (fun _ _ => flag_nn _) (Finset.mem_univ i)
      rw [flag_false e]
      exact Finset.sum_nonneg fun _ _ => flag_nn _
    _ = ∑ i, prob (P i) := Finset.expect_sum_comm _ _ _
    _ ≤ ∑ _i : I, b := Finset.sum_le_sum (fun i _ => bound i)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- General comparison against a uniform law on an equal-sized ambient
sample space, via an injection on the retained subset alone. -/
theorem conditioned {A B : Type*} [Fintype A] [Fintype B] [Nonempty A]
    (P : A → Prop) (hp : 1/2 ≤ prob P) (card : Fintype.card A = Fintype.card B)
    (f : {a // P a} → B) (inj : Function.Injective f)
    (g : B → ℝ) (nn : ∀ b, 0 ≤ g b) :
    (𝔼 a, g (f a)) ≤ 2 * 𝔼 b, g b := by
  have ac : 0 < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
  have bc : 0 < (Fintype.card B : ℝ) := card ▸ ac
  have n : (Fintype.card {a // P a} : ℝ) ≥ Fintype.card B / 2 := by
    rw [prob_card] at hp
    rw [Fintype.card_subtype, ← card]
    linarith only [(le_div_iff₀ ac).mp hp]
  have pc : 0 < (Fintype.card {a // P a} : ℝ) := lt_of_lt_of_le (half_pos bc) n
  have tot : (∑ a, g (f a)) ≤ ∑ b, g b := by
    rw [← Finset.sum_image inj.injOn]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun b _ _ => nn b)
  have pos : 0 ≤ ∑ b, g b := Finset.sum_nonneg (fun b _ => nn b)
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, ← mul_div_assoc]
  apply (div_le_div_iff₀ pc bc).mpr
  refine (mul_le_mul_of_nonneg_right tot bc.le).trans ?_
  linarith only [mul_le_mul_of_nonneg_left n pos]

end Chart

variable {R : Type*} [CommRing R] [Fintype R] {ζ : R}

theorem retention_bound (hz : ζ^2 + ζ + 1 = 0) :
    1 - 3645 * nonunitRate R ≤ prob (retained ζ) := by
  let P (q : Hesse × Hesse × Hesse) (M : Mat3 R) :=
    general q.1 q.2.1 q.2.2 ∧ ¬ Chart.good (Chart.coords ζ q.1 q.2.1 q.2.2 M)
  have cover (M : Mat3 R) (h : ¬retained ζ M) : ∃ q, P q M := by
    by_contra no
    exact h (Chart.retained_of_triples fun i j k g =>
      by_contra fun bad => no ⟨(i,j,k),g,bad⟩)
  have bound (q : Hesse × Hesse × Hesse) : prob (P q) ≤ 5 * nonunitRate R := by
    obtain ⟨i,j,k⟩ := q
    by_cases g : general i j k
    · refine (prob_mono (P := P (i,j,k))
        (Q := fun M => ¬Chart.good (Chart.coords ζ i j k M))
        (fun _ h => h.2)).trans ?_
      have eq := expect_of_bijective _ (Chart.coords_bijective hz g)
        (fun p => flag (¬Chart.good p))
      exact eq.trans_le (Chart.missed_good R)
    · have nn : 0 ≤ nonunitRate R := prob_nn _
      simp only [P,g,false_and,prob,flag_false (id : ¬False),Fintype.expect_const]
      exact mul_nonneg (by norm_num) nn
  have h := Chart.union_prob _ P cover bound
  rw [prob_not] at h
  norm_num [Hesse] at h
  linarith only [h]

theorem retained_half (hz : ζ^2 + ζ + 1 = 0) (small : 2^16 * nonunitRate R ≤ 1) :
    1/2 ≤ prob (retained ζ) := by
  linarith only [retention_bound hz, small]

theorem draw_nonempty (hz : ζ^2 + ζ + 1 = 0) (small : 2^16 * nonunitRate R ≤ 1) :
    Nonempty (DrawMatrices ζ) := by
  have h := retained_half hz small
  rw [prob_card] at h
  by_contra no
  have he : (Finset.univ.filter (retained ζ)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    exact fun M m => no ⟨⟨M,(Finset.mem_filter.mp m).2⟩⟩
  rw [he] at h
  norm_num at h

#print axioms retained_half
#print axioms draw_nonempty
end ConcreteF.Final
