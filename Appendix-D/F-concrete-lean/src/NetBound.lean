import NetAccounting
import PoleAggregate
import FolnerStages

/-!
# Summing the two finite approximations

For each original row on the odd event, a chosen triple either yields
a passing period test in the child chart or leads to a marked regular
part in the original chart, up to the errors in Transports. We make
no assumption of invariance on these parts.
-/

open scoped Classical BigOperators
noncomputable section
namespace ConcreteF.Final
variable {I V J Y : Type*} [Fintype I] [Fintype V] [Fintype J]

omit [Fintype V] in
theorem Stages.make {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    (O : ℕ → I → Prop) (o_inc : ∀ n i, O n i → O (n+1) i)
    (o_bound : ∀ n, mass w (O n) ≤ 1)
    (B : ℕ → J → I → Prop) (b_bound : ∀ n j, mass w (B n j) ≤ 1)
    (C : ℕ → ℕ → I → Prop) (c_inc : ∀ n m i, C n m i → C n (m+1) i)
    (E : ℕ → V → I → Prop)
    (cov : ∀ n, mass w (fun i => O n i ∧ ¬∃ v, E n v i) ≤ allowance) :
    ∃ n < 2^30, ∃ m < 2^30 * (Fintype.card J+1),
      ∃ s : Stages w (E n) J, s.earlier = O n ∧ s.later = O (n+1) ∧
        s.old = C n m ∧ s.new = C n (m+1) ∧ s.ref = B n := by
  obtain ⟨n,hn,dn⟩ := outer_stage hw O o_inc o_bound
  obtain ⟨m,hm,dm⟩ := inner_stage hw (B n) (C n) (c_inc n) (b_bound n)
  exact ⟨n,hn,m,hm,⟨O n,O (n+1),cov n,dn,C n m,C n (m+1),B n,dm⟩,rfl,rfl,rfl,rfl,rfl⟩

variable {w : I → ℝ} {A E : V → I → Prop} {s : Stages w E J}

/-- If the regular term is unavailable, the transported charge for
one triple bounds all remaining successful rows assigned to it. -/
theorem triple_bound (hw : ∀ i, 0 ≤ w i)
    {P : V → I → Prop} {D : I → Prop} (u : Transports s A P D) :
    mass w (fun i => D i ∧ ¬∃ v, A v i) ≤
      18 * allowance + ∑ v, mass (cut w (E v)) (P v) := by
  let Y (x : I) := ∃ v, E v x ∧ P v x
  have step : mass w (fun x => Y (u.c x)) ≤ ∑ v, mass (cut w (E v)) (P v) := by
    rw [mass_equiv _ u.child_wt Y]
    simp only [mass_cut]
    exact mass_exists_le w hw (fun v x => E v x ∧ P v x)
  apply le_trans _ (mass_or hw (u.loss hw) step)
  apply mass_mono hw
  rintro i ⟨D',hA⟩
  by_cases e : Y (u.c i)
  · exact Or.inr e
  exact Or.inl ⟨D',hA,e⟩

/-- A single exceptional set for the original placement allows both
initial branch error and the common incoming group boundary. -/
def Candidates (w : I → ℝ) (O : I → Prop) (D : TripleIndex → I → Prop) :=
  mass w (fun i => O i ∧ ¬∃ t, D t i) ≤ 2 * allowance

theorem assembled_cover (hw : ∀ i, 0 ≤ w i)
    (O : I → Prop) (pass : V → TripleIndex → I → Prop)
    (D : TripleIndex → I → Prop) (assigned : Candidates w O D)
    (move : ∀ t, Transports s A (fun v => pass v t) (D t)) :
    mass w O ≤ 1 + (∑ v, mass (cut w (A v)) O) +
      ∑ v, ∑ t, mass (cut w (E v)) (pass v t) := by
  let q (v : V) := fun i => A v i ∧ O i
  let F (t : TripleIndex) := fun i => D t i ∧ ¬∃ v, A v i
  have step := mass_exists_le w hw q
  have term (t : TripleIndex) := triple_bound hw (move t)
  have all := (mass_exists_le w hw F).trans
    (Finset.sum_le_sum (s := Finset.univ) (fun t _ => term t))
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,number_of_triples,
      nsmul_eq_mul,Finset.sum_comm] at all
  unfold Candidates at assigned
  have upper := mass_or hw assigned (mass_or hw step all)
  apply le_trans _ (upper.trans _)
  · apply mass_mono hw
    intro i hi
    by_cases e : ∃ v, A v i
    · obtain ⟨v,hv⟩ := e
      exact Or.inr (Or.inl ⟨v,hv,hi⟩)
    by_cases d : ∃ t, D t i
    · obtain ⟨t,ht⟩ := d
      exact Or.inr (Or.inr ⟨t,ht,e⟩)
    exact Or.inl ⟨hi,d⟩
  · simp only [mass_cut,q]
    unfold allowance
    norm_num
    linarith

theorem coverage_for_draws (hw : ∀ i, 0 ≤ w i)
    (O : Y → I → Prop) (pass : V → TripleIndex → I → Y → Prop)
    (D : Y → TripleIndex → I → Prop) (assigned : ∀ y, Candidates w (O y) (D y))
    (move : ∀ y t, Transports s A (fun v i => pass v t i y) (D y t)) (y : Y) :
    mass w (O y) ≤ 1 + (∑ v, mass (cut w (A v)) (O y)) +
       poleScore (fun v => cut w (E v)) pass y :=
  assembled_cover hw (O y) (fun v t i => pass v t i y) (D y) (assigned y) (move y)

#print axioms Stages.make
#print axioms triple_bound
#print axioms assembled_cover
#print axioms coverage_for_draws
end ConcreteF.Final
