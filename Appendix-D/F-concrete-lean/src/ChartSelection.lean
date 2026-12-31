import ChartColor
import LocalHessePole
import FROddLift

/-!
# Ordered triples in the odd event

For a retained global placement a positive row seeing an odd number
of each active color gives one of the 432 ordered noncollinear triples.
The index can depend on that row. Its chart takes the normalized anchors
to the second and third vertices and the quadratic section, respectively.
-/

open scoped Classical
open RationalSections RationalSections.LabelHeight RationalSections.Compactness
open RationalSections.Rooted
open RationalSections.Localization (HesseNames HesseLineRule)
open ConcreteF.Final
noncomputable section
namespace ConcreteF.SecondChart
variable {k I : Type*} [Field k] [Fintype I] {w ζ : k} {d : ℕ}
    {M : Mat3 k} {S : Finset (RatFunc k)}
    {wt : I → ℝ} {χ : I → RatFunc k → Fin 4}

/-- The three marks and the color of the fourth determine this event. -/
def OnTriple (c : RatFunc k → Fin 4) (X : Hesse → Pt k) (j : TripleIndex) :=
  Ordered c (X j.val.1) (X j.val.2.1) (X j.val.2.2)

def chartAt (hz : ζ ^ 3 = 1) (ne : ζ ≠ 1) (hm : retained ζ M) (j : TripleIndex) :
    Equiv.Perm (RatFunc k) :=
  gT (draw_good (Nine.quadratic hz ne) hm j.property)

theorem small_draw (ez : RatFunc.C ζ ∈ opSet w d)
    (em : ∀ i j, RatFunc.C (M i j) ∈ opSet w d) (i : Hesse) :
    Bdd w (d+5) (drawPt ζ M i) :=
  drawPt_mem_ops ez em i

theorem normalized_at (hz : ζ ^ 3 = 1) (ne : ζ ≠ 1) (hm : retained ζ M)
    {c : RatFunc k → Fin 4} {j : TripleIndex} (h : OnTriple c (drawPt ζ M) j) :
    seen {0,1,RatFunc.X} (c ∘ chartAt hz ne hm j) :=
  Ordered.normalized h

private theorem names : HesseNames 1 2 3 :=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide⟩

theorem select (hz : ζ^3 = 1) (ne : ζ ≠ 1) (hm : retained ζ M)
    (inc : opSet w (d+14) ⊆ S)
    (ez : RatFunc.C ζ ∈ opSet w d) (em : ∀ i j, RatFunc.C (M i j) ∈ opSet w d)
    {c : RatFunc k → Fin 4} (rule : HesseLineRule (c ∘ drawLabels ζ M))
    (quartets : QuartetsOn S c) (odd : Blocks.parity (c ∘ drawLabels ζ M)) :
    ∃ j : TripleIndex, OnTriple c (drawPt ζ M) j := by
  obtain ⟨i,hi⟩ := odd_uses odd.1
  obtain ⟨j,hj⟩ := odd_uses odd.2.1
  obtain ⟨l,hl⟩ := odd_uses odd.2.2
  have g := names.general rule hi hj hl
  have swapped : HesseNames 3 2 1 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide⟩
  have tri : seen {sec (drawPt ζ M i),sec (drawPt ζ M j),sec (drawPt ζ M l)} c := by
    rw [seen_three,←drawLabels_sec,←drawLabels_sec,←drawLabels_sec]
    change ({(c ∘ drawLabels ζ M) i,(c ∘ drawLabels ζ M) j,
      (c ∘ drawLabels ζ M) l} : Finset (Fin 4)) = _
    rw [hi,hj,hl]
  have q := draw_good (Nine.quadratic hz ne) hm g
  rcases pick_ops q quartets (n := d+5) inc (small_draw ez em i)
    (small_draw ez em j) (small_draw ez em l) tri with p|p|p
  · exact ⟨⟨(i,j,l),g⟩,p⟩
  · exact ⟨⟨(j,i,l),names.swap.general rule hj hi hl⟩,p⟩
  · exact ⟨⟨(l,j,i),swapped.general rule hl hj hi⟩,p⟩

theorem select_ops (law : ArrayLaw S wt χ) (hw : ∀ i, 0 ≤ wt i)
    (hz : ζ^3 = 1) (ne : ζ ≠ 1) (hm : retained ζ M)
    (inc : opSet w (d+14) ⊆ S)
    (ez : RatFunc.C ζ ∈ opSet w d) (em : ∀ i j, RatFunc.C (M i j) ∈ opSet w d)
    (i : I) (hi : 0 < wt i) (odd : Blocks.parity (χ i ∘ drawLabels ζ M)) :
    ∃ j : TripleIndex, OnTriple (χ i) (drawPt ζ M) j :=
  select hz ne hm inc ez em
    (law.draw_line_rule_ops hw hz ne hm
      ((opSet_mono w (show d+7 ≤ d+14 by omega)).trans inc) ez em i hi)
    (law.quartets hw i hi) odd

theorem odd_with_chart (law : ArrayLaw S wt χ) (hw : ∀ i, 0 ≤ wt i)
    (hz : ζ^3 = 1) (ne : ζ ≠ 1) (hm : retained ζ M)
    (inc : opSet w (d+14) ⊆ S)
    (ez : RatFunc.C ζ ∈ opSet w d) (em : ∀ i j, RatFunc.C (M i j) ∈ opSet w d) :
    mass wt (fun i => Blocks.parity (χ i ∘ drawLabels ζ M)) = 4 ∧
    ∀ i, 0 < wt i → Blocks.parity (χ i ∘ drawLabels ζ M) →
      ∃ j : TripleIndex, OnTriple (χ i) (drawPt ζ M) j ∧
        seen {0,1,RatFunc.X} (χ i ∘ chartAt hz ne hm j) := by
  refine ⟨array_draw_odd_ops law hw hz ne hm
    ((opSet_mono w (show d+7 ≤ d+14 by omega)).trans inc) ez em,?_⟩
  intro i hi odd
  obtain ⟨j,g⟩ := select_ops law hw hz ne hm inc ez em i hi odd
  exact ⟨j,g,normalized_at hz ne hm g⟩

#print axioms select
#print axioms select_ops
#print axioms odd_with_chart

end ConcreteF.SecondChart
