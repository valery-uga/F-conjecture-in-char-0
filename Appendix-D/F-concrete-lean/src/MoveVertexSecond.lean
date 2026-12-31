import MoveVertexCover

/-!
# Reduction to the two-ray estimate

The only outstanding estimate in this reduction is the one with two
fixed rays, a specified inactive witness on each, and an arbitrary
supplied extra list. The pair list, its support and the loss allocation
are computed here. The theorem uses the actual finite table and allows
an arbitrary change of chart of bounded arithmetic depth.
-/

open scoped Classical
open RationalSections RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.Motions ConcreteF.SecondChart
noncomputable section
namespace ConcreteF.MoveVertex

theorem union_cost {I A : Type*} [Fintype I] {wt : I → ℝ} (nn : ∀ i, 0 ≤ wt i)
    (P U V : I → Prop) (F : Finset A) (E : A → I → Prop)
    (cov : ∀ i, 0 < wt i → P i → U i ∨ V i ∨ ∃ q ∈ F, E q i)
    {p : ℝ} (cost : ∀ q ∈ F, mass wt (E q) ≤ p) :
    mass wt P ≤ mass wt U + mass wt V + F.card * p := by
  have h : mass wt P ≤ mass wt U + mass wt V + ∑ q ∈ F, mass wt (E q) := by
    unfold mass
    rw [Finset.sum_comm (s := F), ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [← Finset.mul_sum,← mul_add,← mul_add]
    by_cases hi : 0 < wt i
    · apply mul_le_mul_of_nonneg_left _ hi.le
      have hu := flag_nn (U i)
      have hv := flag_nn (V i)
      have hs : 0 ≤ ∑ q ∈ F, flag (E q i) := Finset.sum_nonneg fun q _ => flag_nn _
      by_cases hp : P i
      · rw [flag_true hp]
        rcases cov i hi hp with u|v|⟨q,hq,e⟩
        · rw [flag_true u]
          exact le_trans (le_add_of_nonneg_right hv) (le_add_of_nonneg_right hs)
        · rw [flag_true v]
          exact le_trans (le_add_of_nonneg_left hu) (le_add_of_nonneg_right hs)
        · have h := Finset.single_le_sum (f := fun j => flag (E j i)) (fun j _ => flag_nn _) hq
          rw [flag_true e] at h
          exact h.trans (le_add_of_nonneg_left (add_nonneg hu hv))
      · rw [flag_false hp]
        exact add_nonneg (add_nonneg hu hv) hs
    · rw [le_antisymm (le_of_not_gt hi) (nn i),zero_mul,zero_mul]
  apply h.trans
  refine add_le_add le_rfl ((Finset.sum_le_sum cost).trans_eq ?_)
  rw [Finset.sum_const,nsmul_eq_mul]

variable {k : Type*} [Field k] {N u d : ℕ} {w : k}
    {x y z : k × k} {g : Posn k} {B C D : Color}

/-- The per-pair mass premise. It is only needed on genuinely distinct
nonhorizontal lines, with the two additional points different from their
already specified active partners. -/
def TwoRayHyp (T : Table k) (x y z : k × k) (g : Posn k)
    (B C D : Color) (N : ℕ) (P : Programs k) (q : ℝ) : Prop :=
  SecondChart.det x y z ≠ 0 → ∀ r ∈ usable x y z N,
    mass T.wt (fun i => twoRayEvent x y z g B C D P r (T.colors i)) ≤ q

variable [CharZero k]

theorem pair_input (hxy : x.1 ≠ y.1) (hxz : x.1 ≠ z.1)
    {q : (k × k) × (k × k)} (h : q ∈ usable x y z N) :
    q.1 ≠ y ∧ q.2 ≠ z ∧ q.1.1 ≠ x.1 ∧ q.2.1 ≠ x.1 ∧
    (∃ a : k, sec q.1 = sec x + RatFunc.C a * (sec y - sec x)) ∧
    (∃ b : k, sec q.2 = sec x + RatFunc.C b * (sec z - sec x)) := by
  obtain ⟨r,s⟩ := Finset.mem_product.mp h
  obtain ⟨hr,mr⟩ := Finset.mem_erase.mp r
  obtain ⟨hs,ms⟩ := Finset.mem_erase.mp s
  exact ⟨hr,hs,side_ne hxz mr,side_ne hxy ms,side_on hxy mr,side_on hxz ms⟩

omit [CharZero k] in
theorem pair_depth (hx : Bdd w u x) (hy : Bdd w u y) (hz : Bdd w u z)
    {q : (k × k) × (k × k)} (h : q ∈ usable x y z N) :
    Bdd w (u+N+6) q.1 ∧ Bdd w (u+N+6) q.2 := by
  obtain ⟨r,s⟩ := Finset.mem_product.mp h
  exact ⟨side_depth hx hy hz (Finset.mem_erase.mp r).2,
    side_depth hx hz hy (Finset.mem_erase.mp s).2⟩

theorem second_point_at (T : Table k)
    (test : T.tests w d) (size : (T.expand w d).card ≤ 2*T.core.card)
    (hx : Bdd w u x) (hy : Bdd w u y) (hz : Bdd w u z)
    (hg : small w u g) (hd : 4*u+N+22 ≤ d) (hN : 2 ≤ N)
    (n : named B C D) (hxy : x.1 ≠ y.1) (hxz : x.1 ≠ z.1)
    {P : Programs k} {q : ℝ} (hq : 0 ≤ q)
    (two : TwoRayHyp T x y z g B C D N P q) :
    mass T.wt (fun i => fail x y z g B C D (candidates x y z N P) (T.colors i))
    ≤ 4/(N:ℝ) + (N:ℝ)^4*q := by
  have npos : ∀ i, 0 < T.wt i → triangle B C D x y z g (T.colors i) →
      SecondChart.det x y z ≠ 0 := by
    intro i hi tr he
    exact not_line T test hg (sec_in_chart hg hx (by omega))
      (sec_in_chart hg hy (by omega)) (sec_in_chart hg hz (by omega))
      n i hi tr (on_of_det hxy he)
  have cost (r) (hr : r ∈ usable x y z N) :
      mass T.wt (fun i => twoRayEvent x y z g B C D P r (T.colors i)) ≤ q := by
    by_cases ht : SecondChart.det x y z ≠ 0
    · exact two ht r hr
    refine le_trans ?_ hq
    apply Finset.sum_nonpos
    intro i _
    by_cases he : twoRayEvent x y z g B C D P r (T.colors i)
    · have zero : T.wt i = 0 :=
        le_antisymm (le_of_not_gt (fun h => ht (npos i h he.1))) (T.wt_nn i)
      simp only [zero,zero_mul,le_refl]
    · simp only [flag_false he,mul_zero,le_refl]
  have total := union_cost T.wt_nn
    (fun i => fail x y z g B C D (candidates x y z N P) (T.colors i))
    (fun i => triangle B C D x y z g (T.colors i) ∧ allOn x y z g N C (T.colors i))
    (fun i => triangle B D C x z y g (T.colors i) ∧ allOn x z y g N D (T.colors i))
    (usable x y z N) (fun r i => twoRayEvent x y z g B C D P r (T.colors i))
    (cover T test hx hy hz hg hd n hxy hxz P) cost
  apply total.trans
  apply add_le_add
  · exact (add_le_add (mass_allOn T test size hx hy hz hg hd hN n hxz)
      (mass_allOn T test size hx hz hy hg hd hN n.swap hxy)).trans_eq (by ring)
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast usable_card x y z N) hq

/-- The dyadic choice in Note K with b_* = 1/u. -/
def repeats (u : ℕ) := 16*u
def exponent (u : ℕ) := 9 + Nat.clog 2 (8 * (repeats u)^4 * u)
def tolerance (u : ℕ) : ℝ := ((4:ℝ)^exponent u)⁻¹

theorem tolerance_pos (u : ℕ) : 0 < tolerance u := by unfold tolerance; positivity

theorem pay_tolerance (hu : 0 < u) :
    (repeats u:ℝ)^4 * tolerance u ≤ (8*(u:ℝ))⁻¹ := by
  have h := Nat.le_pow_clog (by decide : 1 < 2) (8 * (repeats u)^4 * u)
  have e : 8 * (repeats u)^4 * u ≤ 4 ^ exponent u :=
    h.trans ((Nat.pow_le_pow_left (by decide : 2 ≤ 4) _).trans
      (Nat.pow_le_pow_right (by decide) (by unfold exponent; omega)))
  unfold tolerance
  rw [← div_eq_mul_inv, ← one_div]
  apply (div_le_div_iff₀ (by positivity : (0:ℝ) < 4 ^ exponent u) (by positivity : 0 < (8:ℝ)*u)).mpr
  rw [one_mul,show (repeats u:ℝ)^4 * (8*(u:ℝ)) = 8*(repeats u:ℝ)^4*u by ring]
  exact_mod_cast e

theorem pay_total (hu : 0 < u) :
    4/(repeats u:ℝ) + (repeats u:ℝ)^4 * tolerance u < (u:ℝ)⁻¹ := by
  refine lt_of_le_of_lt (add_le_add le_rfl (pay_tolerance hu)) ?_
  rw [repeats,Nat.cast_mul,Nat.cast_ofNat]
  have u0 : 0 < (u:ℝ) := by exact_mod_cast hu
  field_simp
  norm_num

theorem second_point (T : Table k)
    (test : T.tests w d) (size : (T.expand w d).card ≤ 2*T.core.card)
    (hx : Bdd w u x) (hy : Bdd w u y) (hz : Bdd w u z)
    (hg : small w u g) (hd : 4*u+repeats u+22 ≤ d) (hu : 0 < u)
    (n : named B C D) (hxy : x.1 ≠ y.1) (hxz : x.1 ≠ z.1)
    {P : Programs k}
    (two : TwoRayHyp T x y z g B C D (repeats u) P (tolerance u)) :
    mass T.wt (fun i =>
        fail x y z g B C D (candidates x y z (repeats u) P) (T.colors i))
      < (u:ℝ)⁻¹ :=
  lt_of_le_of_lt
    (second_point_at T test size hx hy hz hg hd (by unfold repeats; omega)
      n hxy hxz (tolerance_pos _).le two) (pay_total hu)

#print axioms pair_input
#print axioms second_point_at
#print axioms pay_tolerance
#print axioms second_point
end ConcreteF.MoveVertex
