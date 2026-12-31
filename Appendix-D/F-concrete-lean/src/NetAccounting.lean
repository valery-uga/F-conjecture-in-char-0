import FROddDefs
import FRAvg

/-!
# Moving the two alternatives to common lists

This is the measure accounting in Note A, §7. It works on finite rows with
nonnegative real weights. The maps c and m take an original row to the
child and middle rows, respectively. On assigned rows the factorization
is m = b ∘ c. The first approximation is made at the child, the second at
the middle row. Each comparison has a single error even when the number
of places is large.
-/
open scoped Classical BigOperators
noncomputable section
namespace ConcreteF.Final

variable {I J V : Type*} [Fintype I] [Fintype J] [Fintype V]

def allowance : ℝ := 1/2^30
theorem allowance_pos : 0 < allowance := by norm_num [allowance]

theorem mass_exists_le (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (P : J → I → Prop) :
    mass w (fun i => ∃ j, P j i) ≤ ∑ j, mass w (P j) := by
  unfold mass
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (hw i)
  by_cases h : ∃ j, P j i
  · rw [flag_true h]
    obtain ⟨j,hj⟩ := h
    nth_rw 1 [←flag_true hj]
    exact Finset.single_le_sum (f := fun j => flag (P j i)) (fun _ _ => flag_nn _) (Finset.mem_univ j)
  rw [flag_false h]
  exact Finset.sum_nonneg fun _ _ => flag_nn _

def cut (w : I → ℝ) (P : I → Prop) (i : I) := w i * flag (P i)

theorem mass_cut (w : I → ℝ) (P Q : I → Prop) :
    mass (cut w P) Q = mass w (fun i => P i ∧ Q i) := by
  simp only [mass,cut,flag_and,mul_assoc]

theorem mass_or {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) {P Q : I → Prop}
    {a b : ℝ} (u : mass w P ≤ a) (v : mass w Q ≤ b) :
    mass w (fun i => P i ∨ Q i) ≤ a+b :=
  (mass_union_le hw _ _).trans (add_le_add u v)

theorem mass_equiv {w : I → ℝ} (f : Equiv.Perm I)
    (h : ∀ i, w (f i) = w i) (P : I → Prop) :
    mass w (fun i => P (f i)) = mass w P := by
  refine Fintype.sum_equiv f _ _ ?_
  intro i
  exact congrArg (fun u => u * flag (P (f i))) (h i).symm

structure Stages (w : I → ℝ) (E : V → I → Prop) (J : Type*) [Fintype J] where
  earlier : I → Prop
  later : I → Prop
  covered : mass w (fun x => earlier x ∧ ¬∃ v, E v x) ≤ allowance
  outer : mass w (fun x => later x ∧ ¬earlier x) ≤ allowance
  old : I → Prop
  new : I → Prop
  ref : J → I → Prop
  inner : (∑ j, mass w (fun x => ref j x ∧ new x ∧ ¬old x)) ≤ allowance

variable {w : I → ℝ} {A E : V → I → Prop}

/-- The estimates are stated on their own charts. No smallness of the
union over all placements is assumed. -/
structure Transports (s : Stages w E J) (A : V → I → Prop)
    (pass : V → I → Prop) (piece : I → Prop) where
  c : Equiv.Perm I
  m : Equiv.Perm I
  b : Equiv.Perm I
  child_wt : ∀ i, w (c i) = w i
  middle_wt : ∀ i, w (m i) = w i
  factor : ∀ i, piece i → m i = b (c i)
  in_child : ∀ i, piece i → s.later (c i)
  supported : I → Prop
  in_middle : ∀ i, piece i → ¬supported i → s.new (m i)
  pole_loss : mass w (fun i => piece i ∧ supported i ∧
    ∃ v, E v (c i) ∧ ¬pass v (c i)) ≤ allowance
  net : V → J
  first : (∑ v, mass w (fun x => E v x ∧ ¬s.ref (net v) (b x))) ≤ allowance
  middle : V → I → Prop
  compare₁ : mass w (fun x => s.old x ∧ ∃ v, E v (b.symm x) ∧ ¬middle v x) ≤ 6*allowance
  parent : I → Prop
  second : mass w (fun x => (∃ v, middle v x) ∧ ¬parent (m.symm x)) ≤ allowance
  compare₂ : mass w (fun i => parent i ∧ ∃ v, E v (c i) ∧ ¬A v i) ≤ 6*allowance

variable {s : Stages w E J} {pass : V → I → Prop} {piece : I → Prop}

def Transports.missed (u : Transports s A pass piece) (i : I) :=
  piece i ∧ (¬∃ v, A v i) ∧ ¬∃ v, E v (u.c i) ∧ pass v (u.c i)

/-- Per triple, each telescope and each approximation is paid just once. -/
theorem Transports.loss (u : Transports s A pass piece) (hw : ∀ i, 0 ≤ w i) :
    mass w u.missed ≤ 18*allowance := by
  have a := s.outer
  have b := s.covered
  have c := (mass_exists_le w hw (fun v x => E v x ∧ ¬s.ref (u.net v) (u.b x))).trans u.first
  have d := (mass_exists_le w hw (fun j x => s.ref j x ∧ s.new x ∧ ¬s.old x)).trans s.inner
  have e := mass_or hw a (mass_or hw b c)
  have f := mass_or hw d (mass_or hw u.compare₁ u.second)
  rw [← mass_equiv u.c u.child_wt] at e
  rw [← mass_equiv u.m u.middle_wt] at f
  have upper := mass_or hw e (mass_or hw f (mass_or hw u.pole_loss u.compare₂))
  refine le_trans (mass_mono hw ?_) (upper.trans_eq (by ring))
  rintro i ⟨active,na,np⟩
  have h := u.in_child i active
  by_cases he : s.earlier (u.c i)
  · by_cases hv : ∃ v, E v (u.c i)
    · obtain ⟨v,hv⟩ := hv
      by_cases hs : u.supported i
      · exact Or.inr (Or.inr (Or.inl ⟨active,hs,v,hv,fun hit => np ⟨v,hv,hit⟩⟩))
      have hm := u.in_middle i active hs
      have fac := u.factor i active
      by_cases h1 : s.ref (u.net v) (u.b (u.c i))
      · rw [←fac] at h1
        refine Or.inr ?_
        by_cases old : s.old (u.m i)
        · by_cases mid : u.middle v (u.m i)
          · by_cases par : u.parent i
            · exact Or.inr (Or.inr ⟨par,v,hv,fun av => na ⟨v,av⟩⟩)
            exact Or.inl (Or.inr (Or.inr ⟨⟨v,mid⟩,by rwa [Equiv.symm_apply_apply]⟩))
          · have rev : u.b.symm (u.m i) = u.c i := by rw [fac,Equiv.symm_apply_apply]
            exact Or.inl (Or.inr (Or.inl ⟨old,v,by rwa [rev],mid⟩))
        · exact Or.inl (Or.inl ⟨_,h1,hm,old⟩)
      · exact Or.inl (Or.inr (Or.inr ⟨v,hv,h1⟩))
    · exact Or.inl (Or.inr (Or.inl ⟨he,hv⟩))
  · exact Or.inl (Or.inl ⟨h,he⟩)

#print axioms Transports.loss
end ConcreteF.Final
