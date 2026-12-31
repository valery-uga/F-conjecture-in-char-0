import TailScalarPlan

/-! Continuation version of TagScalar. Only the depth of subsequent requests depends on the tail. -/
open scoped Classical
open ConcreteF.Final ConcreteF.Physical ConcreteF.TriEnergy ConcreteF.Motions
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.TriEnergy.Positive (Family)
open ConcreteF.LinearChild (loss pos top)
open ConcreteF.SecondChart (Good Bdd sec gT)
open ConcreteF.TwoCenter (dilation)
open ExplicitCurve (E P)
noncomputable section
namespace ConcreteF.Windows.Regular
set_option maxHeartbeats 1100000
set_option maxRecDepth 4700
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
open ConcreteF.Windows
variable (K : ExplicitCurve.Size)
variable {T : Table Ground} {p u b n : ℕ} {η : ℝ} {x y z : Pt Ground}

theorem scalar_on_pair_tail (core : ChartCore T) (j : ℕ) (big : primeP ≤ p) (le : p ≤ u)
    (later : u ≤ b) (np : n+7 ≤ p) (h : Good x y z)
    (hx : Bdd omegaK n x) (hy : Bdd omegaK n y) (hz : Bdd omegaK n z)
    (he : loss b ≤ η) (room : rise K (j+850) b ≤ actionDepth) :
    ∃ r, b ≤ r ∧ rise K j (E (E r)) ≤ rise K (j+850) b ∧
    ∃ v : ↥(sites r) → T.Point → ℝ,
      Family T v (scalarsAt (dilation (sec y)) r (E (E r)) (rise K j (E (E r)))) (2*η) ∧
      mass T.wt (emptyAt T (bothAt T p (gT h)) v (scalarLevel u)) ≤ 41*loss u := by
  obtain ⟨r,low,cap,⟨a⟩⟩ := scalar_plan_tail K core j big le later np h hx hy hz room
  have hi := (big.trans le).trans later
  have dep : rise K j (E (E r)) ≤ rise K (j+5) r :=
    ((rise K j).mono (Price.budget (E_le_jump 0 _))).trans (rise_after K (by omega) (by omega))
  have paid := ((rise K (j+5)).grows _).trans (cap.trans room)
  have l : n ≤ p := by omega
  obtain ⟨v,mv,ex⟩ := a.join K core.core big le later low paid he (hy.mono l) (hz.mono l)
    (fun _ i => i.1.2)
  have nn := ((pos hi).trans_le he).le
  exact ⟨r,((jump 160).grows _).trans low,dep.trans cap,v,
    Positive.Family.relax T mv (by positivity) le_rfl (fun _ => Finset.subset_union_left),ex⟩


#print axioms scalar_on_pair_tail
end ConcreteF.Windows.Regular
