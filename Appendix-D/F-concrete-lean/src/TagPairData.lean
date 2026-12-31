import TagRowSlice

/-! Realize the comparison data on a horizontal parent and a normalized child. -/
open scoped Classical
open RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.Physical ConcreteF.TriEnergy ConcreteF.Motions
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.TriEnergy.Positive (Family singles)
open ConcreteF.TriEnergy.Signed (atCore moveConst)
open ConcreteF.LinearChild (loss pos top)
open ConcreteF.SecondChart (Good Bdd sec gT pole)
open ConcreteF.Pencil (frame frameRow frame_colors)
open RatFunc (C)
open ExplicitCurve (E)
noncomputable section
namespace ConcreteF.Windows.Regular
set_option maxHeartbeats 960000
set_option maxRecDepth 4600
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {T : Table Ground} {s d p u b r j n : ℕ} {x y z : Pt Ground}
    {f : ↥(sites s) → T.Point → ℝ}

def bothAt (T : Table Ground) (p : ℕ) (m : Posn Ground) (i : T.Active) :=
  childAt T p i ∧ horizontal (plane p) (T.colors i ∘ m)

theorem pair_data (h : Good x y z) (hx : Bdd omegaK p x) (hy : Bdd omegaK p y)
    (hz : Bdd omegaK p z) (big : primeP ≤ p) (le : p ≤ u) (later : u ≤ b)
    (parents : RowSlice T p u b r j) (children : RowSlice (frame T (gT h)) p u b r j)
    (large : primeP ≤ s) (low : s ≤ d) (dr : d ≤ r) (cap : E (E r) ≤ n)
    (side : placed T (sec z-sec y) s n d (2*loss (inputBudget b)) f)
    (const : Family T f (singles moveConst (sites s) n d) (loss (inputBudget b)))
    (seen : mass T.wt (emptyAt T (insidePair T p (gT h)) f (directionLevel u)) ≤ 24*loss u) :
    Nonempty (MatchData T (bothAt T p (gT h)) h u b r j) := by
  have sr := low.trans dr
  have hd := large.trans low
  have l := big.trans le
  have high : primeP ≤ inputBudget b := (l.trans later).trans ((jump 150).grows b)
  have pos := pos high
  have fee : 24*loss (inputBudget b) ≤ fineDrift b := (match_paid l later).2.1
  have cm : C (-(pole x y z)) ∈ opSet omegaK (p+4) := by
    rw [map_neg]
    exact opSet_neg (SecondChart.pole_mem hx hy hz)
  have cc : C (0:Ground) ∈ opSet omegaK (p+4) := by rw [map_zero]; exact opSet_zero _ _
  refine ⟨⟨parents.y,fromFrame T (gT h) children.y,Positive.pad (siteMap sr) f,
    parents.turns _ _ (opSet_mono _ (by omega) (sideM_mem hy hz)) (sideC_mem hy hz),
    frame_dilation (children.turns _ _ cm cc),parents.constants,frame_const children.constants,
    pad_constant sr hd dr cap pos.le (by linarith only [pos,fee]) const,
    pad_move sr hd dr cap (by positivity) (by linarith only [pos,fee]) side,?_,?_,?_⟩⟩
  · exact (mass_mono T.wt_nn (fun _ i => ⟨i.1.1,i.2⟩)).trans parents.cover
  · refine (frame_coverage ?_).trans children.cover
    intro i hi
    have eq : (frame T (gT h)).colors (frameRow T (gT h) i) = T.colors i ∘ gT h :=
      funext (frame_colors T (gT h) i)
    unfold childAt
    rw [eq]
    exact hi.2
  exact pad_cover sr (fun _ v => ⟨v.1,v.1.2,v.2.2⟩) le_rfl seen

#print axioms pair_data
end ConcreteF.Windows.Regular
