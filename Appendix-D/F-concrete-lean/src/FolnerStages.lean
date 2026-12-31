import FRAvg

/-!
# Choosing a common pair of stages by finite telescoping

The weights need not form a probability measure. Only the reference
events are of bounded mass. The input chains need only be increasing
along the finally selected path.
-/

open Finset
open scoped Classical
noncomputable section
namespace ConcreteF.Final

variable {I J : Type*} [Fintype I] [Fintype J] {w : I → ℝ} {N : ℕ}

theorem mass_increment {P Q : I → Prop} (inc : ∀ i, P i → Q i) :
    mass w (fun i => Q i ∧ ¬P i) = mass w Q - mass w P := by
  unfold mass
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : P i
  · simp [flag,h,inc i h]
  · simp [flag,h]

theorem step_from_total (v : ℕ → ℝ) (hN : 0 < N) (z : 0 ≤ v 0)
    {ε : ℝ} (bound : v N ≤ (N : ℝ) * ε) :
    ∃ n < N, v (n+1) - v n ≤ ε := by
  by_contra no
  have strict : ∀ n ∈ range N, ε < v (n+1) - v n :=
    fun n hn => lt_of_not_ge (fun h => no ⟨n,mem_range.mp hn,h⟩)
  have h := sum_lt_sum_of_nonempty (card_pos.mp ((card_range N).symm ▸ hN)) strict
  rw [sum_range_sub,sum_const,card_range,nsmul_eq_mul] at h
  exact h.not_ge ((sub_le_self _ z).trans bound)

/-- The first drop only uses the mass of the final event in the chain. -/
theorem outer_stage_at (hw : ∀ i, 0 ≤ w i) (E : ℕ → I → Prop) (hN : 0 < N)
    (inc : ∀ n < N, ∀ i, E n i → E (n+1) i) (bound : mass w (E N) ≤ 1) :
    ∃ n < N, mass w (fun i => E (n+1) i ∧ ¬E n i) ≤ 1/(N:ℝ) := by
  have h : mass w (E N) ≤ (N:ℝ) * (1 / (N:ℝ)) := by
    rw [mul_one_div,div_self (Nat.cast_pos.mpr hN : 0 < (N:ℝ)).ne']
    exact bound
  obtain ⟨n,hn,v⟩ := step_from_total (fun i => mass w (E i)) hN (mass_nn hw _) h
  exact ⟨n,hn, by rwa [mass_increment (inc n hn)]⟩

theorem outer_stage (hw : ∀ i, 0 ≤ w i) (E : ℕ → I → Prop)
    (inc : ∀ n i, E n i → E (n+1) i) (bound : ∀ n, mass w (E n) ≤ 1) :
    ∃ n < 2^30, mass w (fun i => E (n+1) i ∧ ¬E n i) ≤ 1/2^30 := by
  have hN : 0 < (2:ℕ)^30 := by positivity
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using
    outer_stage_at hw E hN (fun n _ => inc n) (bound _)

/-- The summed bound allows all the reference events to overlap. -/
theorem inner_stage_at (hw : ∀ i, 0 ≤ w i) (B : J → I → Prop) (E : ℕ → I → Prop)
    (hN : 0 < N)
    (inc : ∀ n < N*(Fintype.card J+1), ∀ i, E n i → E (n+1) i)
    (bound : ∀ j, mass w (B j) ≤ 1) :
    ∃ n < N*(Fintype.card J+1),
      (∑ j, mass w (fun i => B j i ∧ (E (n+1) i ∧ ¬E n i))) ≤ 1/(N:ℝ) := by
  let Q := fun n j i => B j i ∧ E n i
  let v := fun n => ∑ j, mass w (Q n j)
  have z : 0 ≤ v 0 := sum_nonneg (fun _ _ => mass_nn hw _)
  let M := N*(Fintype.card J+1)
  have hM : 0 < M := Nat.mul_pos hN (Nat.succ_pos _)
  have total : v M ≤ (M:ℝ) * (1/(N:ℝ)) := by
    have p : 0 < (N : ℝ) := by exact_mod_cast hN
    apply (sum_le_sum (s := univ) (f := fun j => mass w (Q M j))
      (g := fun _ => (1 : ℝ))
      (fun j _ => (mass_mono hw (fun _ h => h.1)).trans (bound j))).trans
    rw [sum_const,card_univ,nsmul_eq_mul,mul_one]
    simp only [M,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    rw [mul_comm (N : ℝ), mul_assoc, mul_one_div, div_self p.ne', mul_one]
    exact le_add_of_nonneg_right zero_le_one
  obtain ⟨n,hn,diff⟩ := step_from_total v hM z total
  refine ⟨n, hn, le_trans (le_of_eq ?_) diff⟩
  dsimp only [v]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  have qi : ∀ i, Q n j i → Q (n+1) j i :=
    fun i h => ⟨h.1,inc n hn i h.2⟩
  rw [← mass_increment qi]
  congr 1
  funext i
  exact propext (by dsimp [Q]; tauto)

theorem inner_stage (hw : ∀ i, 0 ≤ w i) (B : J → I → Prop) (E : ℕ → I → Prop)
    (inc : ∀ n i, E n i → E (n+1) i)
    (bound : ∀ j, mass w (B j) ≤ 1) :
    ∃ n < 2^30*(Fintype.card J+1),
      (∑ j, mass w (fun i => B j i ∧ (E (n+1) i ∧ ¬E n i))) ≤ 1/2^30 := by
  have hN : 0 < (2:ℕ)^30 := by positivity
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using
    inner_stage_at hw B E hN (fun n _ => inc n) bound

#print axioms outer_stage
#print axioms inner_stage
end ConcreteF.Final
