import FRAvg

/-!
# A finite sampling argument for the two rows through a vertex

Randomly assign each probe *pair* to one of K buckets. If at most K
indices are active, a designated active index lies alone among the
active indices in its bucket with probability at least 1/K. In each
bucket, the resulting events coming from different designated indices
are disjoint. This avoids the extra multiplicity factor in Note H.
-/
open scoped Classical BigOperators
open ConcreteF.Final
noncomputable section
namespace ConcreteF.Stars

variable {I G A J : Type*} [Fintype I] [Fintype G] [Fintype A] [Fintype J]

def isolated (s : Finset I) (i : I) (f : I → G) :=
  ∀ j ∈ s, f j = f i → j = i

theorem pair_probability (G : Type*) [Fintype G] [AddCommGroup G] {i j : I} (ne : j ≠ i) :
    (Fintype.card G:ℝ) * prob (fun f : I → G => f j = f i) = 1 := by
  have eq (a : G) : prob (fun f : I → G => f j = f i + a) =
      prob (fun f : I → G => f j = f i) := by
    let shift := fun q : I => if q = i then a else 0
    apply Fintype.expect_equiv (Equiv.addRight shift)
    intro f
    change flag (f j = f i + a) = flag ((f+shift) j = (f+shift) i)
    simp only [Pi.add_apply, shift, if_neg ne, if_true, add_zero]
  calc
    _ = ∑ _ : G, prob (fun f : I → G => f j = f i) := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    _ = ∑ a : G, prob (fun f : I → G => f j = f i + a) :=
      Finset.sum_congr rfl fun a _ => (eq a).symm
    _ = 1 := by
      unfold prob
      rw [← Finset.expect_sum_comm]
      apply Eq.trans _ (Fintype.expect_const (ι := I → G) (1:ℝ))
      apply Finset.expect_congr rfl
      intro f _
      rw [Finset.sum_eq_single_of_mem (f j - f i) (Finset.mem_univ _)]
      · exact flag_true (by abel)
      intro a _ hne
      exact flag_false (fun h => hne (by rw [h]; abel))

theorem iso_lower (G : Type*) [Fintype G] [AddCommGroup G]
    (s : Finset I) (i : I) (hi : i ∈ s) (hc : s.card ≤ Fintype.card G) :
    1 ≤ (Fintype.card G:ℝ) * prob (isolated s i : (I → G) → Prop) := by
  have cover (f : I → G) :
      1 ≤ flag (isolated s i f) + ∑ j ∈ s.erase i, flag (f j = f i) := by
    by_cases h : isolated s i f
    · rw [flag_true h]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => flag_nn _)
    rw [flag_false h,zero_add]
    unfold isolated at h
    push Not at h
    obtain ⟨j,hj,e,ne⟩ := h
    exact (flag_true e).symm.le.trans (Finset.single_le_sum
      (f := fun j => flag (f j = f i)) (fun _ _ => flag_nn _)
      (Finset.mem_erase.mpr ⟨ne,hj⟩))
  have av := Finset.le_expect Finset.univ_nonempty (fun f _ => cover f)
  rw [Finset.expect_add_distrib, Finset.expect_sum_comm] at av
  have mul := mul_le_mul_of_nonneg_left av (show (0:ℝ) ≤ Fintype.card G by positivity)
  rw [mul_one,mul_add,Finset.mul_sum] at mul
  have q (j) (hj : j ∈ s.erase i) :
      (Fintype.card G:ℝ) * (𝔼 f : I → G, flag (f j = f i)) = 1 :=
    pair_probability G (Finset.mem_erase.mp hj).1
  rw [Finset.sum_congr rfl q,Finset.sum_const,nsmul_eq_mul,mul_one] at mul
  have a : (↑(s.erase i).card:ℝ) + 1 ≤ ↑(Fintype.card G) := by
    exact_mod_cast (Finset.card_erase_add_one hi).le.trans hc
  unfold prob
  linarith

def bucket (f : I → G) (b : G) : Finset I := Finset.univ.filter fun i => f i = b

/-- The cost of all isolated translates for one choice of buckets. -/
theorem hash_upper (w : A → ℝ) (u : J → ℝ) (hu : ∀ j, 0 ≤ u j)
    (L : I → A ↪ J) (wt : ∀ i a, u (L i a) = w a)
    (active : J → Finset I) (P : A → Prop)
    (mem : ∀ i a, P a → i ∈ active (L i a))
    (H : Finset I → J → Prop)
    (detect : ∀ i a, P a → ∀ s : Finset I, i ∈ s →
      (∀ j ∈ active (L i a), j ∈ s → j = i) → H s (L i a))
    (cost : ∀ s, mass u (H s) ≤ 2)
    (f : I → G) :
    (∑ q : I × A, w q.2 * flag (P q.2 ∧ isolated (active (L q.1 q.2)) q.1 f)) ≤
      (Fintype.card G : ℝ) * 2 := by
  let M := fun q : I × A => (f q.1,L q.1 q.2)
  let U := Finset.univ.filter fun q : I × A =>
    P q.2 ∧ isolated (active (L q.1 q.2)) q.1 f
  let costAt := fun v : G × J => u v.2 * flag (H (bucket f v.1) v.2)
  have inj : Set.InjOn M (U : Set (I × A)) := by
    rintro ⟨i,a⟩ ha ⟨j,b⟩ hb e
    have eq : f i = f j ∧ L i a = L j b := Prod.mk.inj e
    have ha' : P a ∧ isolated (active (L i a)) i f := (Finset.mem_filter.mp ha).2
    have hb' : P b := (Finset.mem_filter.mp hb).2.1
    have ji : j = i := ha'.2 j (eq.2.symm ▸ mem j b hb') eq.1.symm
    subst j
    exact Prod.ext rfl ((L i).injective eq.2)
  calc
    _ = ∑ q ∈ U, w q.2 := by
      unfold U
      rw [Finset.sum_filter]
      simp only [flag,mul_ite,mul_one,mul_zero]
    _ = ∑ q ∈ U, costAt (M q) := by
      apply Finset.sum_congr rfl
      rintro ⟨i,a⟩ h
      have h' : P a ∧ isolated (active (L i a)) i f := (Finset.mem_filter.mp h).2
      have e : H (bucket f (f i)) (L i a) :=
        detect i a h'.1 _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩)
          (fun j hj hq => h'.2 j hj (Finset.mem_filter.mp hq).2)
      change w a = u (L i a) * flag (H (bucket f (f i)) (L i a))
      rw [flag_true e,mul_one,wt]
    _ = ∑ q ∈ U.image M, costAt q := (Finset.sum_image inj).symm
    _ ≤ ∑ q, costAt q :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => mul_nonneg (hu _) (flag_nn _))
    _ ≤ _ := by
      rw [Fintype.sum_prod_type]
      refine (Finset.sum_le_sum (g := fun _ : G => 2) (fun g _ => cost (bucket f g))).trans_eq ?_
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

/-- If a collection of injections transforms an event into at most K
active indices at each target and has disjoint detection under
isolation, its total mass times the number of indices is at most 2 K². -/
theorem hash_bound (w : A → ℝ) (hw : ∀ a, 0 ≤ w a)
    (u : J → ℝ) (hu : ∀ j, 0 ≤ u j) (L : I → A ↪ J)
    (wt : ∀ i a, u (L i a) = w a)
    (active : J → Finset I) (P : A → Prop) {K : ℕ} (hK : 0 < K)
    (mem : ∀ i a, P a → i ∈ active (L i a))
    (low : ∀ i a, P a → (active (L i a)).card ≤ K)
    (H : Finset I → J → Prop)
    (detect : ∀ i a, P a → ∀ s : Finset I, i ∈ s →
      (∀ j ∈ active (L i a), j ∈ s → j = i) → H s (L i a))
    (cost : ∀ s, mass u (H s) ≤ 2) :
    (Fintype.card I : ℝ) * mass w P ≤ 2 * (K:ℝ)^2 := by
  let : NeZero K := ⟨hK.ne'⟩
  let scores (f : I → Fin K) (q : I × A) :=
    w q.2 * flag (P q.2 ∧ isolated (active (L q.1 q.2)) q.1 f)
  have upper : (𝔼 f, ∑ q, scores f q) ≤ (K:ℝ) * 2 := by
    apply Finset.expect_le Finset.univ_nonempty
    intro f _
    simpa only [Fintype.card_fin] using hash_upper w u hu L wt active P mem H detect cost f
  have lower (i : I) (a : A) :
      w a * flag (P a) ≤ (K:ℝ) * (𝔼 f, scores f (i,a)) := by
    by_cases hp : P a
    · have t := iso_lower (Fin K) _ _ (mem i a hp) (by simpa using low i a hp)
      rw [Fintype.card_fin] at t
      simp only [scores,hp,true_and,flag_true,mul_one,← Finset.mul_expect]
      rw [mul_left_comm]
      exact (mul_le_mul_of_nonneg_left t (hw a)).trans' (mul_one _).symm.le
    simp [scores,hp]
  calc
    _ = ∑ q : I × A, w q.2 * flag (P q.2) := by
      rw [Fintype.sum_prod_type]
      simp only [mass,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    _ ≤ ∑ q, (K:ℝ) * (𝔼 f, scores f q) :=
      Finset.sum_le_sum fun q _ => lower q.1 q.2
    _ = (K:ℝ) * (𝔼 f, ∑ q, scores f q) := by
      rw [Finset.expect_sum_comm,Finset.mul_sum]
    _ ≤ (K:ℝ) * ((K:ℝ) * 2) := mul_le_mul_of_nonneg_left upper (Nat.cast_nonneg _)
    _ = _ := by ring

#print axioms pair_probability
#print axioms iso_lower
#print axioms hash_bound
end ConcreteF.Stars
