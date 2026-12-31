import TagWide

/-! Linear translation in a second plane, read on the original table. -/
open scoped Classical
open RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy ConcreteF.Physical
open ConcreteF.Windows ConcreteF.Pencil
open ConcreteF.JointWindow (UnitVector Across)
open ConcreteF.TriEnergy.Residual.FixedField (sites)
noncomputable section
namespace ConcreteF.LinearChild
set_option maxHeartbeats 900000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {T : Table Ground} {m : Posn Ground} {p u b : ℕ} {α η : ℝ} {h : RatFunc Ground}

theorem shift_linear (hm : small omegaK actionDepth m) (h : RatFunc Ground) (s : Ground) :
    m * Row.motion h s = Row.motion (m h-m 0) s * m := by
  obtain ⟨a,b,r,t,_,_,_,_,formula⟩ := hm
  ext1 v
  simp only [Equiv.Perm.mul_apply,Row.motion,translation_apply,formula,
    map_add,map_mul,sub_const,map_zero]
  ring

theorem on_frame (core : ChartCore T) (hm : small omegaK actionDepth m)
    (j : ℕ) (big : primeP ≤ p) (le : p ≤ u) (later : u ≤ b)
    (la : loss u ≤ α) (el : loss b ≤ η) (one : η ≤ 1)
    (lin : isSection h) (short : h ∈ opSet omegaK u) (room : jump (j+120) b ≤ actionDepth) :
    ∃ s, b ≤ s ∧ jump j s ≤ jump (j+120) b ∧ ∃ f : T.Point → ℝ, UnitVector T f ∧
      Across T f (Row.motion (m h-m 0)) (sites s) (s:ℝ)⁻¹ (jump j s) η ∧
      mass T.wt (fun i => Cert (plane p) (T.colors i ∘ m) ∧
        f (row T T.core i) < loss (jump 110 u)) ≤ α := by
  obtain ⟨s,l,c,g,ug,dg,cov⟩ :=
    translation (core.frame m hm) j big le later la el one lin short room
  refine ⟨s,l,c,shift T m g,FrameSide.push ug,?_,?_⟩
  · intro v hv
    rw [frame_drift T m g (shift_linear hm h v)]
    exact dg v hv
  rw [←frame_mass T m] at cov
  refine (mass_mono T.wt_nn ?_).trans cov
  intro i hi
  have eq : (frame T m).colors (frameRow T m i) = T.colors i ∘ m :=
    funext (frame_colors T m i)
  exact ⟨eq.symm ▸ hi.1,hi.2⟩

#print axioms on_frame
end ConcreteF.LinearChild
