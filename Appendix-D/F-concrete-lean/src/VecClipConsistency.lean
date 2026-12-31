import VecClipRoot

/-!
# Consistency across all places at once

A single uniform ordered cut separates any fixed pair of distinct
indices with probability one quarter. Applying the disjoint test to
the two positive group lengths thus bounds the mass of all conflicting
choices, with no factor depending on the number of places.
-/
open scoped Classical BigOperators
open ConcreteF.Final
noncomputable section
namespace ConcreteF.TriEnergy.Positive

variable {S : Type*} [Fintype S]

theorem crossing_prob {i j : S} (hij : i ≠ j) :
    prob (fun C : Cut S => C i = true ∧ complementCut C j = true) = 1/4 := by
  let h := fun C : Cut S => flag (C i = true ∧ complementCut C j = true)
  let a := Signs.flipAt i
  let b := Signs.flipAt j
  have four (C : Cut S) : h C + h (a C) + h (b C) + h (b (a C)) = 1 := by
    cases hi : C i <;> cases hj : C j <;>
      simp [h,a,b,Signs.flipAt,Signs.changed,complementCut,flag,hij,hij.symm,hi,hj]
  have same (p : Equiv.Perm (Cut S)) : (𝔼 C, h (p C)) = 𝔼 C, h C :=
    Fintype.expect_equiv p _ _ (fun _ => rfl)
  have e : (𝔼 C, (h C + h (a C) + h (b C) + h ((a.trans b) C))) = 1 := by
    exact (Finset.expect_congr rfl (fun C _ => four C)).trans (Fintype.expect_const 1)
  rw [Finset.expect_add_distrib,Finset.expect_add_distrib,Finset.expect_add_distrib,
    same a,same b,same (a.trans b)] at e
  change (𝔼 C, h C) = 1/4
  linarith

variable {k : Type*} [Field k] (T : Table k)
  {τ δ u : ℝ} {E : T.Active → Prop} {f g : S → T.Point → ℝ}
  {X Y : S → Finset (Posn k)} {P : Cut S → Finset (Posn k)}

structure Family (f : S → T.Point → ℝ) (X : S → Finset (Posn k)) (u : ℝ) : Prop where
  finite : ∀ i, FiniteVec T (f i)
  pos : ∀ i, 0 ≤ f i
  size : ∑ i, sqNorm T (f i) ≤ 1
  motion : ∃ r : S → ℝ, (∑ i, (r i)^2) ≤ u^2 ∧ ∀ i, Signed.Moves T (f i) (X i) (r i)

theorem family_of_signed {b h : T.Point → ℝ} {σ : ℝ}
    (s : Signed.Result T E b h f X σ τ δ u) : Family T f X u :=
  ⟨s.finite,s.pos,s.size,s.motion⟩

def conflict (E : T.Active → Prop) (f g : S → T.Point → ℝ) (τ : ℝ) (p : T.Active) :=
  E p ∧ ∃ i j, i ≠ j ∧ τ ≤ f i (row T T.core p) ∧ τ ≤ g j (row T T.core p)

def cutConflict (E : T.Active → Prop) (f g : S → T.Point → ℝ)
    (τ : ℝ) (A : Cut S) (p : T.Active) :=
  E p ∧ τ ≤ radial T f A (row T T.core p) ∧ τ ≤ radial T g (complementCut A) (row T T.core p)

theorem conflict_prob (p : T.Active) (h : conflict T E f g τ p) :
    1/4 ≤ prob (fun A : Cut S => cutConflict T E f g τ A p) := by
  obtain ⟨e,i,j,ne,hi,hj⟩ := h
  rw [← crossing_prob ne]
  refine prob_mono fun A a => ⟨e,hi.trans ?_,hj.trans ?_⟩
  · exact le_radial T a.1 f _
  · exact le_radial T a.2 g _

theorem conflict_mean (E : T.Active → Prop) (f g : S → T.Point → ℝ) (τ : ℝ) :
    mass T.wt (conflict T E f g τ) * (1/4) ≤
      𝔼 A : Cut S, mass T.wt (cutConflict T E f g τ A) := by
  let h := fun p A => cutConflict T E f g τ A p
  change wgt T.wt (fun p => flag (conflict T E f g τ p)) * (1/4) ≤
    𝔼 A, mass T.wt (fun p => h p A)
  rw [← wgt_mul,← mass_expect T.wt h]
  refine wgt_mono T.wt_nn fun p => ?_
  by_cases he : conflict T E f g τ p
  · rw [flag_true he, one_mul]
    exact conflict_prob T p he
  · rw [flag_false he, zero_mul]
    exact prob_nn _

theorem family_moves (hu : 0 ≤ u) (hf : Family T f X u)
    (inc : ∀ C i, C i = true → P C ⊆ X i) (C : Cut S) :
    Signed.Moves T (radial T f C) (P C) u := by
  obtain ⟨r,hr,dr⟩ := hf.motion
  exact radial_moves T hf.finite hu hr C _ (fun i hi a ha => dr i a (inc C i hi ha))

/-- Note I §6. The two families can coincide. -/
theorem consistent (hu : 0 ≤ u) (hf : Family T f X u) (hg : Family T g Y u)
    (left : ∀ C i, C i = true → P C ⊆ X i)
    (right : ∀ C i, C i = true → P C ⊆ Y i)
    (sep : ∀ C, DisjointTest T E (P C) (P (complementCut C)) τ (δ/4) u) :
    mass T.wt (conflict T E f g τ) ≤ δ := by
  have one (C : Cut S) : mass T.wt (cutConflict T E f g τ C) ≤ δ/4 :=
    sep C _ _ (radial_finite T hf.finite C) (radial_finite T hg.finite _)
      (radial_nn T _ _) (radial_nn T _ _) (radial_norm T hf.finite hf.size _)
      (radial_norm T hg.finite hg.size _) (family_moves T hu hf left C)
      (family_moves T hu hg right _)
  have m := (conflict_mean T E f g τ).trans
    (Finset.expect_le Finset.univ_nonempty (fun C _ => one C))
  linarith only [m]

#print axioms crossing_prob
#print axioms family_of_signed
#print axioms consistent
end ConcreteF.TriEnergy.Positive
