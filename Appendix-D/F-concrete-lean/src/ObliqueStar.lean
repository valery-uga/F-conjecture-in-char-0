import ObliqueAnchor

/-!
# Translation exclusion for a named odd anchor on a supporting line

The five marks include an inactive mark on the line and another one
off it. The size of the test list is charged at the usual frame size.
-/
open scoped Classical
open RationalSections RationalSections.Rooted RationalSections.LabelHeight
open RationalSections.Compactness
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.BranchGeometry
open ConcreteF.TriEnergy.Residual.FixedField
open ConcreteF.SecondChart
open ExplicitCurve (E)
noncomputable section
namespace ConcreteF.Oblique
set_option maxHeartbeats 1200000
set_option maxRecDepth 4400
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

variable {T : Table Ground} {V : Hesse → Pt Ground} {t : TripleIndex}
    {i : T.Active} {s : Index} {n u : ℕ} {α : ℝ}

theorem reads (h : Good (V t.val.1) (V t.val.2.1) (V t.val.2.2))
    (e : anchor V t (T.colors i) s) :
    Row.namedEvent T (sec (V t.val.2.1)) 1 (sec (V t.val.2.2)-sec (V t.val.2.1)) s.1
      (five (V t.val.1) (V t.val.2.1) (V t.val.2.2) (V s.2.1) (V s.2.2)) i := by
  obtain ⟨axis,_,cy,cz,cx,ca,cl⟩ := e
  intro j
  change s.1.val (T.colors i (Row.basePoint _ _ _ _ _)) = _
  fin_cases j
  · simpa [five,Row.basePoint] using cy
  · simpa [five,Row.basePoint] using cz
  · change s.1.val (T.colors i (Row.basePoint (sec (V t.val.2.1)) 1
      (sec (V t.val.2.2)-sec (V t.val.2.1)) 0 (ratio (V s.2.1) (V t.val.2.1) (V t.val.2.2)))) = 0
    rw [on_axis h.zy axis,ca,s.1.property]
  · exact (congrArg (s.1.val ∘ T.colors i) (position h.zy (V t.val.1))).trans cx
  · exact (congrArg (s.1.val ∘ T.colors i) (position h.zy (V s.2.2))).trans
      ((congrArg s.1.val cl).trans s.1.property)

theorem exclude (core : Core T) (big : primeP ≤ u) (le : n+4 ≤ u)
    (room : frameSize u ≤ actionDepth)
    (h : Good (V t.val.1) (V t.val.2.1) (V t.val.2.2))
    (mem : ∀ j, Bdd omegaK n (V j))
    (aa : α ∈ Set.Ioc (0:ℝ) 1) (inv : α⁻¹ ≤ (starInput u:ℝ)) (s : Index) :
    TranslationExclusion T (fun i => anchor V t (T.colors i) s)
      ((starScalars u).image (Row.motion (sec (V t.val.2.2)-sec (V t.val.2.1)))) α
      (starRate u) := by
  have high := (Windows.Regular.p100 big).trans (star_ge u)
  have cap := Row.wide_bound high
  have inc := le.trans ((star_ge _).trans ((Nat.le_add_right _ _).trans cap))
  by_cases out : ¬ runs (sec (V t.val.2.1)) (sec (V t.val.2.2)-sec (V t.val.2.1)) (sec (V s.2.2))
  · exact Row.translation_exclusion T aa (high.trans ((Nat.le_add_right _ _).trans cap))
      (inv.trans (Nat.cast_le.mpr ((Nat.le_add_right _ _).trans cap)))
      (marks h out (mem _) (mem _) (mem _) (mem s.2.1) (mem _) inc)
      core.tests core.expand ((Row.need_wide high).trans room) s.1 _
      (fun _ e => reads h e)
  exact Row.empty_exclusion T _ aa.1 _ (fun _ e => out e.2.1)

#print axioms exclude
end ConcreteF.Oblique
