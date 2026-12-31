import TagQuadraticFrame

/-! Uniform full-window translation on quadratic directions for a named chart. -/
open scoped Classical
open ExplicitCurve (E P)
open RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy ConcreteF.Physical
open ConcreteF.Windows ConcreteF.SecondChart
open ConcreteF.JointWindow (UnitVector Across Valid)
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open RatFunc (C X)
noncomputable section
namespace ConcreteF.LinearChild
set_option maxHeartbeats 1000000
set_option maxRecDepth 4300
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {T : Table Ground} {m : Posn Ground} {p u b : ℕ} {η : ℝ}
    {x y z : Pt Ground} {a l c : Ground}

theorem full_quadratic (core : ChartCore T) (j : ℕ)
    (big : primeP ≤ p) (le : p+12 ≤ u) (later : u ≤ b)
    (el : loss b ≤ η) (one : η ≤ 1)
    (h : Good x y z) (hx : Bdd omegaK p x) (hy : Bdd omegaK p y) (hz : Bdd omegaK p z)
    (ha : C a ∈ opSet omegaK p) (hl : C l ∈ opSet omegaK p) (hc : C c ∈ opSet omegaK p)
    (room : jump (j+270) b ≤ actionDepth) :
    ∃ s, b ≤ s ∧ jump j s ≤ jump (j+270) b ∧ ∃ f : T.Point → ℝ, UnitVector T f ∧
      Across T f (Row.motion (quad a l c)) (sites s) (loss s) (jump j s) (2*η) ∧
      mass T.wt (fun i => shared T p (gT h) i ∧ f (row T T.core i) < dualLevel u) ≤ 3*loss u := by
  obtain ⟨v,q,mv,lin,mq,eq⟩ := quadratic_chart h hx hy hz ha hl hc
  have paid := later.trans (((jump (j+270)).grows _).trans room)
  have small := (small_gT h hx hy hz).mono ((by omega : p+5 ≤ u).trans paid)
  have const : isSection (C v) := ⟨0,v,by simp [RationalSections.LabelHeight.lin]⟩
  rw [←eq]
  exact on_pair core small j big (by omega) later el one const (opSet_mono _ le mv)
    lin (opSet_mono _ le mq) room

theorem square_eq (v : Ground) :
    quad 1 (-(v+v)) (v*v) = (X-C v)^2 := by
  simp only [quad,map_one,map_neg,map_add,map_mul]
  ring

theorem square_shift (core : ChartCore T) (j : ℕ)
    (big : primeP ≤ p) (le : p+18 ≤ u) (later : u ≤ b)
    (el : loss b ≤ η) (one : η ≤ 1)
    (h : Good x y z) (hx : Bdd omegaK p x) (hy : Bdd omegaK p y) (hz : Bdd omegaK p z)
    (v : Ground) (hv : C v ∈ opSet omegaK (p+4))
    (room : jump (j+270) b ≤ actionDepth) :
    ∃ s, b ≤ s ∧ jump j s ≤ jump (j+270) b ∧ ∃ f : T.Point → ℝ, UnitVector T f ∧
      Across T f (Row.motion ((X-C v)^2)) (sites s) (loss s) (jump j s) (2*η) ∧
      mass T.wt (fun i => shared T p (gT h) i ∧ f (row T T.core i) < dualLevel u) ≤ 3*loss u := by
  have hl : C (-(v+v)) ∈ opSet omegaK (p+6) := by
    rw [map_neg,map_add]
    exact opSet_neg (opSet_add hv hv)
  have hc : C (v*v) ∈ opSet omegaK (p+6) := by
    rw [map_mul]
    exact opSet_mono _ (by omega) (opSet_mul hv hv)
  have ha : C (1:Ground) ∈ opSet omegaK (p+6) := by rw [map_one]; exact opSet_one _ _
  have d := Nat.le_add_right p 6
  obtain ⟨s,bs,ks,f,hf,mov,bad⟩ := full_quadratic core j (big.trans d)
    (by omega : p+6+12 ≤ u) later el one h (hx.mono d) (hy.mono d) (hz.mono d) ha hl hc room
  rw [square_eq] at mov
  exact ⟨s,bs,ks,f,hf,mov,(mass_mono T.wt_nn (fun _ i =>
    ⟨⟨i.1.1.mono (plane_mono d),i.1.2.mono (plane_mono d)⟩,i.2⟩)).trans bad⟩

#print axioms square_shift
end ConcreteF.LinearChild
