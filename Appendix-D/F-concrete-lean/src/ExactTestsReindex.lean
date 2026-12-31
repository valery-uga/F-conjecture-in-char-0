import ExactTestsData

/-!
# Transporting an integer sign certificate

Changing the names of the finite labels changes neither the allowed
color tests nor the signed height sum. Boundedness of the coefficient
search follows from the same strict-separator theorem before and after
the change of labels.
-/

open RationalSections RationalSections.LabelHeight
open ZeroMain
namespace ConcreteF.Exact
noncomputable section

variable {A B : Type}

/-- The induced bijection of retained subsets. -/
def rows (e : A ≃ B) : PsiIndex A ≃ PsiIndex B where
  toFun := moveLabels e
  invFun := moveLabels e.symm
  left_inv t := by
    apply Subtype.ext
    change (t.val.map e.toEmbedding).map e.symm.toEmbedding = t.val
    have q : e.toEmbedding.trans e.symm.toEmbedding = Function.Embedding.refl A :=
      by ext i; simp
    rw [Finset.map_map,q,Finset.map_refl]
  right_inv t := by
    apply Subtype.ext
    change (t.val.map e.symm.toEmbedding).map e.toEmbedding = t.val
    have q : e.symm.toEmbedding.trans e.toEmbedding = Function.Embedding.refl B :=
      by ext i; simp
    rw [Finset.map_map,q,Finset.map_refl]

theorem rows_image (e : A ≃ B) (T : PsiIndex A) {C : Type*} [DecidableEq C]
    (f : B → C) : (rows e T).val.image f = T.val.image (f ∘ e) := by
  change (T.val.map e.toEmbedding).image f = _
  classical
  rw [Finset.map_eq_image,Finset.image_image]
  rfl

variable [Fintype A] [Fintype B]

theorem signs_transport (e : A ≃ B) {d : PsiIndex A → ℕ} {d' : PsiIndex B → ℕ}
    (hd : ∀ t, d' (rows e t) = d t)
    {a : PsiIndex A → ℤ} {a' : PsiIndex B → ℤ} (ha : ∀ t, a' (rows e t) = a t)
    (good : Bounds.Signs d a) : Bounds.Signs d' a' := by
  obtain ⟨pos,neg⟩ := good
  constructor
  · intro c hc
    have full : ({1,2,3} : Finset (Fin 4)) ⊆ Finset.univ.image (c ∘ e) := by
      intro i hi
      obtain ⟨j,_,ej⟩ := Finset.mem_image.mp (hc hi)
      obtain ⟨v,rfl⟩ := e.surjective j
      exact Finset.mem_image.mpr ⟨v,Finset.mem_univ _,ej⟩
    refine (pos (c ∘ e) full).trans_eq ?_
    rw [Finset.sum_filter,Finset.sum_filter]
    refine Fintype.sum_equiv (rows e) _ _ ?_
    intro t
    rw [rows_image,ha]
  · refine Eq.trans_lt ?_ neg
    symm
    apply Fintype.sum_equiv (rows e)
    intro t
    rw [ha,hd]

theorem signs_exists (e : A ≃ B) {d : PsiIndex A → ℕ} {d' : PsiIndex B → ℕ}
    (hd : ∀ t, d' (rows e t) = d t) :
    (∃ a, Bounds.Signs d a) ↔ ∃ a', Bounds.Signs d' a' := by
  constructor
  · rintro ⟨a,h⟩
    exact ⟨a ∘ (rows e).symm,signs_transport e hd (by intro t; simp) h⟩
  rintro ⟨a',h⟩
  have rev (t : PsiIndex B) : d (rows e.symm t) = d' t := by
    change d ((rows e).symm t) = d' t
    rw [← hd ((rows e).symm t),Equiv.apply_symm_apply]
  refine ⟨a' ∘ rows e,signs_transport e.symm rev ?_ h⟩
  intro t
  exact congrArg a' ((rows e).apply_symm_apply t)

theorem winners_transport [DecidableEq A] [DecidableEq B] (e : A ≃ B)
    {m : ℕ} (hm : 1 ≤ m) {d : PsiIndex A → ℕ} {d' : PsiIndex B → ℕ}
    (le : ∀ t, d t ≤ m) (hd : ∀ t, d' (rows e t) = d t) :
    (Bounds.winners m d).Nonempty ↔ (Bounds.winners m d').Nonempty := by
  have le' (t : PsiIndex B) : d' t ≤ m := by
    obtain ⟨u,rfl⟩ := (rows e).surjective t
    rw [hd]
    exact le u
  rw [Bounds.winners_iff _ hm le,Bounds.winners_iff _ hm le']
  exact signs_exists e hd

#print axioms signs_exists
#print axioms winners_transport
end
end ConcreteF.Exact
