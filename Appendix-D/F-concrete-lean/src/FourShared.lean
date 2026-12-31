import FourPack
import FourMany

/-! Close the simultaneous group estimate. The sole remaining analytic input is exclusion of complex places. -/
open scoped Classical
open ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy ConcreteF.Physical
open ConcreteF.TriEnergy.Positive (Family)
open ConcreteF.TriEnergy.Signed (atCore)
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.SecondChart (Good Bdd sec gT)
open ConcreteF.LinearChild (loss pos top)
open ConcreteF.Pencil (frame frameRow frame_colors frame_mass)
open RationalSections.Localization (AllPlaces placeNorm)
open ExplicitCurve (E H P Size)
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 1250000
set_option maxRecDepth 4800
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
open Regular Horizontal
variable {T : Table Ground} {p u b s r w x n d v j t : ℕ} {τ δ η ρ : ℝ}
    {A B : T.Active → Prop} {m : Posn Ground} {F : Face}
    {a y c : Pt Ground} {h : Good a y c} {K : Size}

open LinearChild (Menu good active short)
variable {k : Menu p} {ok : good k}


theorem shared_estimate (core : Nested T) : SharedEstimate T := by
  intro p r big low j room
  have pr := ((jump 1000).grows p).trans low
  obtain ⟨x,bx,cap,all⟩ := all_faces core big pr j room
  have rx := ((jump 1120).grows r).trans bx
  have px := pr.trans rx
  have hx := big.trans px
  obtain ⟨le,pu,qw,_,_⟩ := plane_budget big
  have extra : p+9 ≤ coreRadius p := (SecondChart.plus_nine (p100 big)).trans (P_le_jump 110 _)
  have le' : p+22 ≤ x :=
    (show p+22 ≤ outerRadius p by omega).trans ((jump_order (by decide : 120 ≤ 1000) _).trans
      (low.trans rx))
  have time := (observation_budget big pr).2.1.trans bx
  have high := big.trans (((jump 20).grows _).trans qw)
  refine ⟨x,rx,cap,?_⟩
  intro k ok
  obtain ⟨a,miss⟩ := (all k ok).pack hx le'
  exact ⟨⟨observerLevel p,observationTime p,qw,le_rfl,time,loss (observerLevel p),le_rfl,
    top high,a,miss⟩⟩

theorem all_colors (core : Nested T) : ColorEstimates T :=
  Colors.estimates core.env (Colors.from_vertices core.env.charts.core
    (Colors.vertices core.env.charts.core (from_shared core.env (shared_estimate core))))

theorem positive_of_complex (arch : ∀ T : Table Ground, Nested T → ComplexEstimate T) :
    checkProposed = true :=
  positive_of_nested (fun T core => from_colors core.env (all_colors core) (arch T core))

#print axioms positive_of_complex
end ConcreteF.Windows.Observe

