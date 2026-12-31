import ObserveParentActive

/-! The two horizontal experiments on their normalized charts. -/
open scoped Classical
open RatFunc (C X)
open RationalSections.LabelHeight (sub sub_const sub_var)
open ConcreteF.Final ConcreteF.TriEnergy
noncomputable section
namespace ConcreteF.Windows.Observe.Horizontal
set_option maxHeartbeats 850000
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD


open RationalSections.Localization (placeNorm AllPlaces)
open ConcreteF.Motions
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ExplicitCurve (E)
variable {B m : ℕ} {v : AllPlaces Ground} {s : Ground} {star : Bool}
variable {N i M n H K : ℕ} {e a L : ℝ} {s : Schedule N}
    {T : Table Ground} {J : Type} [Fintype J] {D : J → Chart T}
    {U : Finset (Posn Ground)}

open RationalSections.Compactness (Paint)
variable {F : J → Chart T}
open ConcreteF.SecondChart
open RationalSections.LabelHeight
variable {d : J → Face}

theorem Face.general (l : Face) (by' : Bdd omegaK B l.y) (bz : Bdd omegaK B l.z) :
    General true false (B+1) l.side := by
  refine ⟨0,l.z.1-l.y.1,l.z.2-l.y.2,?_,⟨⟨?_,?_,?_⟩,fun _ =>
    ⟨rfl,sub_ne_zero.mpr l.good.zy⟩,by simp,by simp⟩⟩
  · simp only [side,sec,poly,lin,map_zero,map_sub]
    ring
  · rw [map_zero]; exact opSet_zero _ _
  · rw [map_sub]; exact opSet_sub bz.1 by'.1
  rw [map_sub]; exact opSet_sub bz.2 by'.2

theorem Face.side_box (l : Face) (big : primeP ≤ B)
    (by' : Bdd omegaK B l.y) (bz : Bdd omegaK B l.z) :
    l.side ∈ box true v (lineDepth B) (rowPrice B) := by
  have anc (x : Pt Ground) (h : Bdd omegaK B x) : Anchor true B (sec x) :=
    ⟨0,x.1,x.2,by simp [sec,lin,poly],fun _ => rfl,by rw [map_zero]; exact opSet_zero _ _,h⟩
  exact basic_diff big (anc _ bz) (anc _ by')

theorem Parent.near (h : Parent D d (s.B (i+1))) (p : Profiles D s i e)
    (b : Precision s i m n M e L) (g : Grid (E (s.B (i+1))) M) (j : J) (l : Fin M) :
    C (g.value l)*(d j).side ∈ (D j).tests s i := by
  have big := s.big (i+1)
  have w := g.tiny l _ (Residual.FixedField.sites_mono (E.grows _) ((p.p j).motion.2 i p.lt).2.1)
  have h₁ := box_scale ((d j).side_box big (v:=(D j).v) (h.by' j) (h.bz j))
    (opSet_mono _ (Nat.le_add_right _ 2) (g.depth l)) w
  have up := (E.grows _).trans ((before _).trans ((s.narrow i p.lt).trans (s.base i)))
  have hi := (width_cost ((s.big i).trans (s.base i))).2.2.trans (s.later i p.lt)
  have fit := b.depth
  have nn : 0 ≤ margin (s.B (i+1)) := by unfold margin rowPrice; positivity
  unfold Chart.tests Ladder.tests
  rw [h.lin]
  exact box_mono (by change _ ≤ s.D (i+1)-1; omega)
    ((show margin (s.B (i+1)) ≤ 12 * margin (s.B (i+1)) by linarith only [nn]).trans (margin_small big)) h₁

omit [Fintype J] in
theorem Parent.general (h : Parent D d (s.B (i+1))) (b : Precision s i m n M e L)
    (g : Grid (E (s.B (i+1))) M) (j : J) {l t : Fin M} (ne : l ≠ t) :
    General (D j).linear (D j).starred (s.request i)
      (C (g.value t)*(d j).side-C (g.value l)*(d j).side) := by
  rw [h.lin,h.plain,←sub_mul,←map_sub]
  have up := (E.grows _).trans (line_grows (s.B (i+1)))
  have cost := (Nat.add_le_add up (by decide : 1 ≤ 1))
  exact general_up (general_scale (general_up ((d j).general (h.by' j) (h.bz j)) cost)
    (sub_ne_zero.mpr (g.inj.ne ne.symm))
    (by rw [map_sub]; exact opSet_mono _ (by unfold lineDepth; omega) (opSet_sub (g.depth _) (g.depth _))))
    b.depth

#print axioms Parent.general
end ConcreteF.Windows.Observe.Horizontal
