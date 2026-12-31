import TagSupply

/-! Place comparisons need both families on a common finite set. -/
open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.Motions
open RationalSections.Localization (AllPlaces)
noncomputable section
namespace ConcreteF.TriEnergy.Positive

variable {I J : Type} [Fintype I] {A : Type} [Zero A]

def pad (e : I ↪ J) (f : I → A) (j : J) : A :=
  if h : ∃ i, e i = j then f h.choose else 0

theorem pad_in (e : I ↪ J) (f : I → A) (i : I) : pad e f (e i) = f i := by
  have h : ∃ l, e l = e i := ⟨i,rfl⟩
  rw [pad,dif_pos h,e.injective h.choose_spec]

theorem pad_out (e : I ↪ J) (f : I → A) {j : J} (h : ¬∃ i, e i = j) :
    pad e f j = 0 := by rw [pad,dif_neg h]

variable [Fintype J]

theorem pad_sum (e : I ↪ J) (f : I → A) (p : A → ℝ) (z : p 0 = 0) :
    ∑ j, p (pad e f j) = ∑ i, p (f i) := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)) (f := fun j => p (pad e f j))
    (by intro j _ h; rw [pad_out e f (by simpa using h),z]), Finset.sum_map]
  simp only [pad_in]

variable {T : Table Ground} {f : I → T.Point → ℝ} {η : ℝ}
    {X : I → Finset (Posn Ground)} {Y : J → Finset (Posn Ground)}

theorem Family.pad_to (fam : Family T f X η) (e : I ↪ J)
    (le : ∀ i, Y (e i) ⊆ X i) : Family T (pad e f) Y η := by
  obtain ⟨r,hr,dr⟩ := fam.motion
  refine ⟨?_,?_,?_,pad e r,?_,?_⟩
  · intro j
    by_cases h : ∃ i, e i = j
    · obtain ⟨i,rfl⟩ := h
      rw [pad_in]
      exact fam.finite i
    rw [pad_out _ _ h]
    exact finiteVec_zero T
  · intro j
    by_cases h : ∃ i, e i = j
    · obtain ⟨i,rfl⟩ := h
      rw [pad_in]
      exact fam.pos i
    rw [pad_out _ _ h]
  · exact (pad_sum e f (sqNorm T) (sqNorm_zero T)).le.trans fam.size
  · exact (pad_sum e r (fun t => t^2) (by norm_num)).le.trans hr
  intro j v hv
  by_cases h : ∃ i, e i = j
  · obtain ⟨i,rfl⟩ := h
    rw [pad_in,pad_in]
    exact dr i v (le i hv)
  rw [pad_out _ _ h,pad_out _ _ h,show shift T v 0 = 0 by rfl,sub_self,rootNorm_zero]

#print axioms Family.pad_to
end ConcreteF.TriEnergy.Positive
