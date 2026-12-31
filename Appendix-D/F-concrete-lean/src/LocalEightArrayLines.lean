import LocalEightArray

/-!
Pointwise line and constant quartet restrictions on every positive
row of an array, including arrays with missing active colors.
-/
open Set
open scoped Classical
open RationalSections RationalSections.LabelHeight RationalSections.Compactness
noncomputable section
namespace ConcreteF.Final

variable {k I : Type*} [Field k] [Fintype I]
    {S : Finset (RatFunc k)} {wt : I → ℝ} {χ : I → RatFunc k → Fin 4}

theorem ArrayLaw.lines (h : ArrayLaw S wt χ) (hw : ∀ i, 0 ≤ wt i)
    (i : I) (hi : 0 < wt i) : LinesOn S (χ i) := by
  by_cases used : ∃ t, seen t (χ i)
  · exact arrayMass_at (LinesOn S) (h.correct hw).lines i hi used
  intro y v a b c _ _ _ ha hb hc
  apply used
  refine ⟨{y+RatFunc.C a*v,y+RatFunc.C b*v,y+RatFunc.C c*v},?_⟩
  rw [seen_image]
  simp only [Finset.coe_insert,Finset.coe_singleton,image_insert_eq,image_singleton,ha,hb,hc]

theorem ArrayLaw.quartets (h : ArrayLaw S wt χ) (hw : ∀ i, 0 ≤ wt i)
    (i : I) (hi : 0 < wt i) : QuartetsOn S (χ i) := by
  by_cases used : ∃ t, seen t (χ i)
  · exact arrayMass_at (QuartetsOn S) (h.correct hw).quartets i hi used
  intro a _ b _ c _ p _ _ _
  apply fourth_label
  intro cover
  have hit (j : Fin 4) : ∃ x, χ i x = j := by
    have q : j ∈ ({χ i a,χ i b,χ i c,χ i p} : Finset (Fin 4)) := by rw [cover]; simp
    simp only [Finset.mem_insert,Finset.mem_singleton] at q
    rcases q with h'|h'|h'|h'
    · exact ⟨a,h'.symm⟩
    · exact ⟨b,h'.symm⟩
    · exact ⟨c,h'.symm⟩
    · exact ⟨p,h'.symm⟩
  exact used (proper_seen ⟨χ i,⟨hit 1,hit 2,hit 3⟩⟩)

#print axioms ArrayLaw.lines
#print axioms ArrayLaw.quartets
end ConcreteF.Final
