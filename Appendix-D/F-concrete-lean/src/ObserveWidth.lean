import ObserveTestSum

/-! Bounds valid for both the complex and finite absolute values. -/
open scoped Classical
open RatFunc (C)
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 700000
variable {k I A : Type*} [Field k] [Fintype I] {n : ℕ} {r : ℝ}
    {h : RatFunc k} {w : A → RatFunc k} (v : AbsoluteValue k ℝ)

theorem total_bound (a : I → I → A → k) (u : Draw A I n) (hr : 0 ≤ r)
    (small : ∀ i j t, v (a i j t) ≤ r) :
    v (total a u) ≤ (Fintype.card I:ℝ)^2 * n * r := by
  unfold total
  refine (v.sum_le _ _).trans ?_
  have le (j : I × I × Fin n) : v ((u j).elim 0 (a j.1 j.2.1)) ≤ r := by
    cases u j with
    | none => simpa using hr
    | some t => exact small _ _ _
  refine (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => le j)).trans_eq ?_
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_prod,
    Fintype.card_fin,Nat.cast_mul]
  ring

theorem delta_bound (b : BasisData h w I) (i : I) (u z : Draw A I n) (hr : 0 ≤ r)
    (small : ∀ j l t, v (b.parts i j l t) ≤ r) :
    v (b.delta i u z) ≤ 2 * (Fintype.card I:ℝ)^2 * n * r := by
  refine (map_sub_le_add v _ _).trans ?_
  exact (add_le_add (total_bound v _ z hr small) (total_bound v _ u hr small)).trans_eq (by ring)

theorem unit_of_small {x : k} (hx : v x < 1) : ∃ u : kˣ, u.val = 1+x := by
  have ne : 1+x ≠ 0 := by
    intro h
    have eq : x = -1 := by linear_combination h
    rw [eq,v.map_neg,map_one] at hx
    exact lt_irrefl _ hx
  exact ⟨Units.mk0 _ ne,rfl⟩

#print axioms delta_bound
end ConcreteF.Windows.Observe
