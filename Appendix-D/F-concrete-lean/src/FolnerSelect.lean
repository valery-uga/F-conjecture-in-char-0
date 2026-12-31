import NetAccounting
import FolnerStages

/-!
# The reference list can depend on the outer stage

A second telescoping argument is run only after the first index has
been fixed. In particular the size of the inner list and the set of
places are allowed to vary across the finitely many outer offers.
-/

open scoped Classical BigOperators
noncomputable section
namespace ConcreteF.Final

variable {I : Type*} [Fintype I] {w : I → ℝ}
  {J V : ℕ → Type*} [∀ n, Fintype (J n)]

theorem Stages.make_dependent_at (hw : ∀ i, 0 ≤ w i)
    (O : ℕ → I → Prop) (o_inc : ∀ n < 2^30, ∀ i, O n i → O (n+1) i)
    (o_bound : mass w (O (2^30)) ≤ 1)
    (B : ∀ n, J n → I → Prop) (b_bound : ∀ n < 2^30, ∀ j, mass w (B n j) ≤ 1)
    (C : ℕ → ℕ → I → Prop)
    (c_inc : ∀ n < 2^30, ∀ m < 2^30 * (Fintype.card (J n)+1),
      ∀ i, C n m i → C n (m+1) i)
    (E : ∀ n, V n → I → Prop)
    (cov : ∀ n < 2^30, mass w (fun i => O n i ∧ ¬∃ v, E n v i) ≤ allowance) :
    ∃ n < 2^30, ∃ m < 2^30 * (Fintype.card (J n)+1),
      ∃ s : Stages w (E n) (J n), s.earlier = O n ∧ s.later = O (n+1) ∧
        s.old = C n m ∧ s.new = C n (m+1) ∧ s.ref = B n := by
  have hp : 0 < (2:ℕ)^30 := by positivity
  obtain ⟨n,hn,dn⟩ := outer_stage_at hw O hp o_inc o_bound
  obtain ⟨m,hm,dm⟩ := inner_stage_at hw (B n) (C n) hp (c_inc n hn) (b_bound n hn)
  simp only [Nat.cast_pow,Nat.cast_ofNat] at dn dm
  exact ⟨n,hn,m,hm,⟨O n,O (n+1),cov n hn,dn,C n m,C n (m+1),B n,dm⟩,
    rfl,rfl,rfl,rfl,rfl⟩

theorem Stages.make_dependent (hw : ∀ i, 0 ≤ w i)
    (O : ℕ → I → Prop) (o_inc : ∀ n i, O n i → O (n+1) i)
    (o_bound : ∀ n, mass w (O n) ≤ 1)
    (B : ∀ n, J n → I → Prop) (b_bound : ∀ n j, mass w (B n j) ≤ 1)
    (C : ℕ → ℕ → I → Prop) (c_inc : ∀ n m i, C n m i → C n (m+1) i)
    (E : ∀ n, V n → I → Prop)
    (cov : ∀ n, mass w (fun i => O n i ∧ ¬∃ v, E n v i) ≤ allowance) :
    ∃ n < 2^30, ∃ m < 2^30 * (Fintype.card (J n)+1),
      ∃ s : Stages w (E n) (J n), s.earlier = O n ∧ s.later = O (n+1) ∧
        s.old = C n m ∧ s.new = C n (m+1) ∧ s.ref = B n :=
  Stages.make_dependent_at hw O (fun n _ => o_inc n) (o_bound _)
    B (fun n _ => b_bound n) C (fun n _ m _ => c_inc n m) E (fun n _ => cov n)

#print axioms Stages.make_dependent
#print axioms Stages.make_dependent_at
end ConcreteF.Final
