import PoleChild

/-!
# Excluding an unsuccessful child for a named confined row

Here the color of the fourth mark is already assumed correct. All
remaining failures in the child are estimated by the two ray paths.
The indices of the two Hesse partners are fixed until the last union.
-/
open scoped Classical
open RationalSections RationalSections.Rooted RationalSections.LabelHeight
open RationalSections.Compactness
open ConcreteF.Final ConcreteF.Motions ConcreteF.Windows ConcreteF.Physical
open ConcreteF.SecondChart
open RatFunc (C X)
open ExplicitCurve (P E)
noncomputable section
namespace ConcreteF.ManyPole.Ray
set_option maxHeartbeats 1500000
set_option maxRecDepth 4700
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

structure Fit (n B D u b a : ℕ) : Prop where
  min : 2048 ≤ u
  first : u ≤ a
  num : 3*count u ≤ a
  affine : b+13 ≤ a
  enough : count u ≤ b
  room : radius (count u) ≤ b
  input : n+7 ≤ b
  inv : n+5+(n+5)+8 ≤ B
  original : n+originDepth u b+9 ≤ B
  probes : b+15 ≤ B
  witness : E (P a) ≤ B
  child : B ≤ D
  high : B ≤ actionDepth

variable {T : Table Ground} {n B D u b a : ℕ}
variable {V : Hesse → Pt Ground} {t : TripleIndex} {j l : Hesse}
variable {x y z : Pt Ground} {s : Pt Ground × Pt Ground × Pt Ground} {p : Paint}

def failure (T : Table Ground) (g : Good x y z) (n B D : ℕ) (p : Paint)
    (s : Pt Ground × Pt Ground × Pt Ground) (i : T.Active) :=
  Support.Extra n x y z (T.colors i) s ∧ Support.colors x y z (T.colors i) p ∧
  Support.confined B y z (T.colors i) ∧ Ordered (T.colors i) x y z ∧
  ¬Weak (plane D) (T.colors i ∘ gT g)

theorem from_failure (fit : Fit n B D u b a) (g : Good x y z)
    (hx : Bdd omegaK n x) (hy : Bdd omegaK n y) (hz : Bdd omegaK n z)
    {i : T.Active} (h : failure T g n B D p s i) :
    initial T (gT g) p u b a 0 (ratio s.2.1 y z) 1 (pole x y z) i := by
  obtain ⟨ex,col,line,ord,bad⟩ := h
  have le : n+2 ≤ D := by have := fit.inv; have := fit.child; omega
  refine ⟨child_event g hy hz ex col ord le (fit.witness.trans fit.child) bad,
    ?_,?_,?_, original_free g hx hy hz col line fit.original⟩
  · simpa only [name,Function.comp_apply,map_one,gT_one] using col.2.2
  · simpa only [name,Function.comp_apply,map_zero,gT_zero] using col.2.1
  · simpa only [name,Function.comp_apply,other_constant g ex.left,ex.cy] using col.2.1

def fixed (T : Table Ground) (V : Hesse → Pt Ground) (t : TripleIndex)
    (g : Good (V t.val.1) (V t.val.2.1) (V t.val.2.2)) (n B D : ℕ) (p : Paint)
    (s : Pt Ground × Pt Ground × Pt Ground) (j l : Hesse) (i : T.Active) :=
  failure T g n B D p s i ∧ Partners V (T.colors i) t j l

theorem named (core : Core T) (fit : Fit n B D u b a)
    (g : Good (V t.val.1) (V t.val.2.1) (V t.val.2.2))
    (mem : ∀ v, Bdd omegaK n (V v)) (p : Paint)
    (s : Pt Ground × Pt Ground × Pt Ground) (j l : Hesse) :
    mass T.wt (fixed T V t g n B D p s j l) ≤ 2*(u:ℝ)⁻¹ := by
  by_cases live : ∃ i, fixed T V t g n B D p s j l i
  case neg =>
    push Not at live
    refine le_trans (b:=0) ?_ (by positivity)
    simp [mass,live]
  obtain ⟨i,hf,pr⟩ := live
  let x := V t.val.1
  let y := V t.val.2.1
  let z := V t.val.2.2
  have hx := mem t.val.1
  have hy := mem t.val.2.1
  have hz := mem t.val.2.2
  have sm := small_gT g hx hy hz
  have inb := fit.input
  have step := fit.affine
  have cost := fit.high
  have data : Data omegaK b 0 (ratio s.2.1 y z) 1 (pole x y z)
      (direction g (V j)) (residue g (V j)) := by
    refine ⟨?_,opSet_mono _ (by omega : n+2 ≤ b)
      (ratio_mem ((mem_points _).mp hf.1.my) hy hz),low.one _ _,
      opSet_mono _ (by omega : n+3 ≤ b) (pole_mem hx hy hz),
      (direction_low g hx hy hz (mem j)).up inb,(residue_low g hx hy hz (mem j)).up (by omega)⟩
    rw [low,map_zero]
    exact opSet_zero _ _
  have nd : ratio s.2.1 y z-0 ≠ 0 := by
    rw [sub_zero]; exact extra_ne g hf.1.left hf.1.ny
  have h := two_paths fit.min fit.first fit.num fit.affine fit.enough fit.room
    (fit.probes.trans cost) (sm.mono (by omega : n+5 ≤ a)) (sm.inv.mono (fit.inv.trans cost))
    (fit.witness.trans cost) core.tests core.expand data nd
    ((other_low g hx hy hz (mem j) (mem l)).up inb)
    (nonzero g pr.good) (other_ne g pr.good pr.ne) p
  refine (mass_mono T.wt_nn ?_).trans h
  rintro r ⟨fail,pr'⟩
  refine ⟨from_failure fit g hx hy hz fail,?_⟩
  intro eq
  apply pr'.colors
  have eq' := p.val.injective eq
  exact (congrArg (T.colors r) (partner_one g pr.good).symm).trans
    (eq'.trans (congrArg (T.colors r) (partner_two g pr.good pr.onRay sm)))

#print axioms named
end ConcreteF.ManyPole.Ray
