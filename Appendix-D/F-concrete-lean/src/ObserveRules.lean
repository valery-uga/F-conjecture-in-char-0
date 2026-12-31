import ObserveSix

/-! The finite measure on the disjoint union of charts used by Note P. -/
open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 800000
set_option maxRecDepth 4400
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {T : Table Ground} {J : Type} [Fintype J]
    {C : J → Chart T} {U : Finset (Posn Ground)} {i N : ℕ} {s : Schedule N} {e : ℝ}
open ConcreteF.Motions
open RationalSections RationalSections.Compactness RationalSections.LabelHeight
variable {d n : ℕ}

omit [Fintype J] in
theorem rules (core : Core T) (within : U ⊆ T.expand omegaK actionDepth)
    (chart : ∀ j, small omegaK d (C j).g) (cap : d+n+4 ≤ actionDepth)
    (b : Rows T J U) (pos : 0 < density C U b) :
    LinesOn (opSet omegaK n) (localColor C U b) ∧
      QuartetsOn (opSet omegaK n) (localColor C U b) := by
  have src := core.tests b.2.1.val (within b.2.1.property)
  let g := (C b.1).g
  have hg := chart b.1
  have test : ArrayLaw (opSet omegaK n) T.weights
      (fun i => T.read (b.2.1.val,i) ∘ g) := by
    intro t inc
    have sub : t.image g ⊆ opSet omegaK actionDepth := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      exact opSet_mono _ cap (hg.act (inc hx))
    rw [←hg.height_image t,←src _ sub]
    unfold mass
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [seen_image,Finset.coe_image,Set.image_comp,g]
  have high : 0 < T.weights b.2.2 := by
    by_contra! non
    have z := le_antisymm non (T.nn _)
    simp [density,Row.density,Table.W,Table.vol,z] at pos
  exact ⟨test.lines T.nn _ high,test.quartets T.nn _ high⟩

omit [Fintype J] in
theorem lines (core : Core T) (within : U ⊆ T.expand omegaK actionDepth)
    (hi : i < N) (ok : ∀ j, ∃ δ, (C j).allowed s δ)
    (cap : s.D i+(s.D (i+1)+5)+4 ≤ actionDepth) : LineRule C U s i := by
  have ready := fun j => ((ok j).choose_spec.2 i hi)
  intro b hb
  refine ⟨_,(rules core within (fun j => (ready j).1) cap b hb).1,?_⟩
  intro j u hu
  obtain ⟨a,l,c,eq,_,ha,hl,hc⟩ := (ready b.1).2.2 j
  have bd := (s.base (i+1))
  have op : u ∈ opSet omegaK (s.D (i+1)-1+4) := (Finset.mem_filter.mp hu).1
  rw [eq]
  exact opSet_add (opSet_mono _ (by omega) (poly_depth ha hl hc))
    (opSet_mono _ (by omega) op)

#print axioms lines
end ConcreteF.Windows.Observe
