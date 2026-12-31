import FRBase

/-!
# A finite count for passing poles

This is the pointwise argument of Note S §§4–5, equivalently Note T §4.
Instead of tracing a shortest path in a Cayley graph we find a threshold
between two observed averages with an empty interval above it. All the
tested periods preserve the corresponding binary cut exactly. By centering
the cut and using finite orthogonality we then obtain the same sharp bound.
-/

open scoped Classical BigOperators
noncomputable section
namespace ConcreteF.Final

variable {R C : Type*} [CommRing R] [Fintype R]

private theorem vacant (H : R → ℝ) (ε : ℝ) (he : 0 < ε) :
    ∃ i : Fin (Fintype.card R + 1), ∀ x : R,
      H 0 + i.val * ε < H x → H 0 + (i.val + 1 : ℝ) * ε < H x := by
  by_contra! no
  choose a ha hb using no
  have n : ∀ i j, i < j → a i ≠ a j := by
    intro i j hij e
    have h : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by
      exact_mod_cast (show i.val + 1 ≤ j.val from hij)
    have f := hb i
    rw [e] at f
    exact (ha j).not_ge (f.trans (add_le_add_right (mul_le_mul_of_nonneg_right h he.le) _))
  have inj : Function.Injective a := by
    intro i j e
    exact le_antisymm (le_of_not_gt (fun h => n j i h e.symm)) (le_of_not_gt (fun h => n i j h e))
  have h := Fintype.card_le_of_injective a inj
  rw [Fintype.card_fin] at h
  omega

private theorem exact_cut (H : R → ℝ) (gap : 1/2 < H 1 - H 0) :
    ∃ f : R → ℝ, (∑ u, f u) = 0 ∧ 0 < ∑ u, (f u)^2 ∧
      ∀ v u : R, |H v - H u| ≤ 1 / (4 * (Fintype.card R : ℝ)) → f v = f u := by
  let ε : ℝ := 1 / (4 * (Fintype.card R : ℝ))
  have q : (0:ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨i,hi⟩ := vacant H ε he
  let cut : ℝ := H 0 + i.val * ε
  have low : H 0 ≤ cut := le_add_of_nonneg_right (by positivity)
  have mul : (i.val : ℝ) * ε ≤ 1/4 := by
    have le : (i.val : ℝ) ≤ Fintype.card R := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    calc
      _ ≤ Fintype.card R * ε := mul_le_mul_of_nonneg_right le he.le
      _ = _ := by unfold ε; field_simp
  have high : cut < H 1 := by unfold cut; linarith
  let y : R → ℝ := fun u => flag (cut < H u)
  let μ : ℝ := (∑ u, y u) / Fintype.card R
  let f : R → ℝ := fun u => y u - μ
  refine ⟨f,?_,?_,?_⟩
  · simp only [f,Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    unfold μ
    field_simp
    ring
  · have ex : ∃ u, f u ≠ 0 := by
      by_contra! allzero
      have s := allzero 0
      have t := allzero 1
      simp [f,y,flag,high,not_lt.mpr low] at s t
      linarith
    obtain ⟨u,hu⟩ := ex
    exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨u,Finset.mem_univ u,sq_pos_of_ne_zero hu⟩
  · intro u v uv
    change |H u - H v| ≤ ε at uv
    have hu := (abs_le.mp uv).1
    have hv := (abs_le.mp uv).2
    have e : cut < H u ↔ cut < H v := by
      constructor
      · intro h
        have hw := hi u h
        unfold cut
        linarith
      · intro h
        have hw := hi v h
        unfold cut
        linarith
    simp only [f,y,e]

private theorem orthogonal_poles (f : R → ℝ) (hf : (∑ u, f u) = 0)
    {a b : R} (ab : IsUnit (a-b)) (z : R) :
    (∑ v : R, ∑ u : R, f (u + a * (v-z)) * f (u + b * (v-z))) = 0 := by
  let e : R × R → R × R := fun p =>
    (p.2 + a * (p.1-z), p.2 + b * (p.1-z))
  have inj : Function.Injective e := by
    rintro ⟨v,u⟩ ⟨v',u'⟩ eq
    obtain ⟨ea,eb⟩ := Prod.mk.inj eq
    have ev : v = v' := ab.mul_left_cancel (by linear_combination ea - eb)
    subst v'
    exact Prod.ext rfl (add_right_cancel ea)
  have h := Fintype.sum_bijective e (Finite.injective_iff_bijective.mp inj)
    (fun p : R × R => f (p.2 + a * (p.1-z)) * f (p.2 + b * (p.1-z)))
    (fun p : R × R => f p.1 * f p.2) (fun _ => rfl)
  simpa only [Fintype.sum_prod_type, ← Finset.mul_sum, hf, mul_zero, Finset.sum_const_zero] using h

variable [Fintype C]

private theorem pole_second (f : R → ℝ) (hf : (∑ u, f u) = 0) (m : C → R)
    (diff : ∀ i j, i ≠ j → IsUnit (m i - m j)) (z : R) :
    (∑ v : R, ∑ u : R, (∑ i, f (u + m i * (v-z)))^2) =
      (Fintype.card C : ℝ) * (Fintype.card R * ∑ u, (f u)^2) := by
  let g := fun v u i => f (u + m i * (v-z))
  have diag (i j : C) : (∑ v, ∑ u, g v u i * g v u j) =
      if i = j then (Fintype.card R : ℝ) * ∑ u, (f u)^2 else 0 := by
    split
    next e =>
      subst j
      have step (v : R) : (∑ u, g v u i * g v u i) = ∑ u, (f u)^2 := by
        simp only [← sq]
        exact Equiv.sum_comp (Equiv.addRight (m i * (v-z))) (fun u => (f u)^2)
      simp only [step, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    next e => exact orthogonal_poles f hf (diff _ _ e) _
  have h (v u : R) : (∑ i, g v u i)^2 = ∑ i, ∑ j, g v u i * g v u j := by
    rw [sq, Finset.sum_mul]
    simp only [Finset.mul_sum]
  change (∑ v, ∑ u, (∑ i, g v u i)^2) = _
  simp only [h]
  have s1 (v : R) : (∑ u, ∑ i, ∑ j, g v u i * g v u j) =
      ∑ i, ∑ j, ∑ u, g v u i * g v u j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
  have s2 (i : C) : (∑ v, ∑ j, ∑ u, g v u i * g v u j) =
      ∑ j, ∑ v, ∑ u, g v u i * g v u j := Finset.sum_comm
  simp only [s1]
  rw [Finset.sum_comm]
  simp only [s2, diag, Fintype.sum_ite_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The density of the test set times the number of distinct first residues
of passing poles is at most one. The same function H works for every
candidate pole. The index type C needs only one pole per first residue. -/
theorem pole_count (H : R → ℝ) (gap : 1/2 < H 1 - H 0) (m : C → R)
    (diff : ∀ i j, i ≠ j → IsUnit (m i - m j)) (K : R → Prop) (a : R)
    (drift : ∀ i y, K y → ∀ r, |H (r + m i * (y-a)) - H r| ≤
      1 / (4 * (Fintype.card R : ℝ))) :
    (Fintype.card C : ℝ) * prob K ≤ 1 := by
  obtain ⟨f,hf,pos,cut⟩ := exact_cut H gap
  have exactPeriod (v : R) (hv : K v) (u : R) (i : C) : f (u + m i * (v-a)) = f u :=
    cut _ _ (drift i v hv u)
  let q := ∑ u, (f u)^2
  let n : ℝ := Fintype.card C
  let e (v : R) := ∑ u, (∑ i, f (u + m i * (v-a)))^2
  have lower (v : R) : flag (K v) * (n^2 * q) ≤ e v := by
    by_cases h : K v
    · apply le_of_eq
      rw [flag_true h,one_mul]
      simp only [n,q,e,exactPeriod v h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_pow, Finset.mul_sum]
    rw [flag_false h,zero_mul]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have total : (∑ v, e v) = n * (Fintype.card R * q) := pole_second f hf m diff a
  have le := Finset.sum_le_sum (s := Finset.univ) (fun v _ => lower v)
  rw [← Finset.sum_mul, total] at le
  have hr : (0:ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos
  rcases isEmpty_or_nonempty C with empty | inhabited
  · simp
  have hn : 0 < n := by unfold n; exact_mod_cast Fintype.card_pos
  change n * prob K ≤ 1
  rw [prob, Finset.expect_eq_sum_div_card, Finset.card_univ, ← mul_div_assoc,
    div_le_iff₀ hr, one_mul]
  apply (mul_le_mul_iff_left₀ (mul_pos hn (show 0 < q from pos))).mp
  calc
    _ = (∑ v, flag (K v)) * (n^2 * q) := by ring
    _ ≤ _ := le
    _ = _ := by ring

theorem pole_count_le (H : R → ℝ) (gap : 1/2 < H 1 - H 0) (m : C → R)
    (diff : ∀ i j, i ≠ j → IsUnit (m i - m j)) (K : R → Prop) (a : R)
    (drift : ∀ i y, K y → ∀ r, |H (r + m i * (y-a)) - H r| ≤
      1 / (4 * (Fintype.card R : ℝ)))
    {θ : ℝ} (hθ : 0 < θ) (dense : θ ≤ prob K) :
    (Fintype.card C : ℝ) ≤ 1 / θ := by
  rw [le_div_iff₀ hθ]
  exact (mul_le_mul_of_nonneg_left dense (Nat.cast_nonneg _)).trans
    (pole_count H gap m diff K a drift)

#print axioms pole_count
#print axioms pole_count_le
end ConcreteF.Final
