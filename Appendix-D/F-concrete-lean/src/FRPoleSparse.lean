import FRPoleGap
import FRMomSample

/-!
# Two independent samples and transportation for the sparse event

The first measure lives on the initial group slices. The second may
have more mass because it lives on the enlarged set of slices. For a
fixed pair of constants all pieces use the same transporting map, so
disjointness of the original pieces controls the total transferred mass.
-/

open scoped Classical BigOperators
noncomputable section
namespace ConcreteF.Final.PoleData

variable {V I U A : Type*} [Fintype V] [Fintype I] [Fintype U] [Fintype A]

theorem move_disjoint (w : I → ℝ) (W : U → ℝ) (hW : ∀ u, 0 ≤ W u)
    (S : V → I → Prop) (disj : ∀ i v v', S v i → S v' i → v = v')
    (T : U → Prop) (gate : V → Prop)
    (move : (∃ v, gate v) → ∃ e : I → U, Function.Injective e ∧
      (∀ i, w i ≤ W (e i)) ∧ ∀ i v, gate v → S v i → T (e i)) :
    (∑ v, mass w (S v) * flag (gate v)) ≤ mass W T := by
  by_cases ok : ∃ v, gate v
  · obtain ⟨e,inj,weight,im⟩ := move ok
    have hi (i : I) : (∑ v, w i * flag (S v i) * flag (gate v)) ≤
        W (e i) * flag (T (e i)) := by
      by_cases seen : ∃ v, S v i ∧ gate v
      · obtain ⟨v,hv,hg⟩ := seen
        rw [Finset.sum_eq_single_of_mem v (Finset.mem_univ v),flag_true hv,flag_true hg,
          flag_true (im _ _ hg hv),mul_one,mul_one,mul_one]
        · exact weight i
        intro v' _ ne
        rw [flag_false (show ¬S v' i from fun h => ne (disj i v' v h hv)),mul_zero,zero_mul]
      have z (v : V) : w i * flag (S v i) * flag (gate v) = 0 := by
        by_cases h : S v i
        · rw [flag_false (show ¬gate v from fun g => seen ⟨v,h,g⟩),mul_zero]
        rw [flag_false h,mul_zero,zero_mul]
      rw [Finset.sum_eq_zero (fun v _ => z v)]
      exact mul_nonneg (hW _) (flag_nn _)
    simp only [mass, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum (fun i _ => hi i)).trans ?_
    let f (u : U) := W u * flag (T u)
    change ∑ i, f (e i) ≤ ∑ u, f u
    rw [← Finset.sum_image (f := f) (g := e) inj.injOn]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => mul_nonneg (hW _) (flag_nn _))
  rw [Finset.sum_eq_zero (fun v _ => by rw [flag_false (show ¬gate v from fun g =>
    ok ⟨v,g⟩),mul_zero])]
  exact mass_nn hW _

variable [Nonempty A]

/-- A separate argument using the local residue projection supplies
the gate and the color implications in the geometric application. -/
theorem sparse_bound (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (W : U → ℝ)
    (hW : ∀ u, 0 ≤ W u) (S : V → I → Prop)
    (disj : ∀ i v v', S v i → S v' i → v = v')
    (gate : V → A × A → Prop) (enough : ∀ v, 1/2 ≤ prob (gate v))
    (P Q : U → A → Prop) (T : U → Prop)
    {N : ℕ} (n : 0 < N) {θ : ℝ} (ht : θ ≤ 1 / (N:ℝ))
    (move : ∀ x : A × A, (∃ v, gate v x) → ∃ e : I → U, Function.Injective e ∧
       (∀ i, w i ≤ W (e i)) ∧ ∀ i v, gate v x → S v i →
         prob (P (e i)) ≤ θ ∧ prob (Q (e i)) ≤ θ ∧
         P (e i) x.1 ∧ Q (e i) x.2 ∧ T (e i))
    (samples : ∀ x y : Fin N → A,
      mass W (fun u => hit (P u) x ∧ hit (Q u) y ∧ T u) ≤ 4 * (N:ℝ)) :
    (∑ v, mass w (S v)) ≤ 32 / (N:ℝ) := by
  let G (u : U) := prob (P u) ≤ θ ∧ prob (Q u) ≤ θ
  let see (u : U) (x : A × A) := G u ∧ P u x.1 ∧ Q u x.2 ∧ T u
  have bound (x : A × A) : (∑ v, mass w (S v) * flag (gate v x)) ≤
      mass W (fun u => see u x) := by
    apply move_disjoint w W hW S disj _ (fun v => gate v x)
    intro ok
    obtain ⟨e,inj,wle,gen⟩ := move x ok
    refine ⟨e,inj,wle,fun i v g s => ?_⟩
    obtain ⟨pr,qr,p,q,t⟩ := gen i v g s
    exact ⟨⟨pr,qr⟩,p,q,t⟩
  have low : (∑ v, mass w (S v)) * (1/2) ≤ wgt W (fun u => prob (see u)) := by
    rw [Finset.sum_mul, mass_expect]
    refine le_trans ?_ (expect_mono bound)
    change _ ≤ (𝔼 x, mass (fun v => mass w (S v)) (fun v => gate v x))
    rw [← mass_expect]
    exact Finset.sum_le_sum fun v _ =>
      mul_le_mul_of_nonneg_left (enough v) (mass_nn hw _)
  have fact (u : U) : prob (see u) =
      flag (G u) * prob (P u) * prob (Q u) * prob (fun _ : Unit => T u) := by
    rw [prob_prod]
    simp only [see,prob,flag_and,Fintype.expect_const,← Finset.mul_expect,← Finset.expect_mul]
    ring
  have h := mom_two_samples W hW P Q (fun u (_ : Unit) => T u) n ht (fun x y _ => samples x y)
  simp only [fact] at low
  have val : 4 * (4 * (N : ℝ)) / (N : ℝ)^2 = (32 / (N:ℝ)) * (1/2) := by
    have hn := Nat.cast_pos (α := ℝ) |>.mpr n
    field_simp
    ring
  exact (mul_le_mul_iff_left₀ (by norm_num : (0:ℝ) < 1/2)).mp (low.trans (h.trans_eq val))

#print axioms move_disjoint
#print axioms sparse_bound
end ConcreteF.Final.PoleData
