import PolePriceLocal

/-! A finite list of candidate pole charts, independent of the final drift. -/
open scoped Classical
open RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.Physical ConcreteF.Motions
open ConcreteF.LinearChild (loss pos top)
open ExplicitCurve (P E)
open RatFunc (C X)
noncomputable section
namespace ConcreteF.Windows.PoleWork
set_option maxHeartbeats 1050000
set_option maxRecDepth 4600
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {T : Table Ground} {p x : ℕ}
open LinearChild (Window synchronized joinLevel triangle shared)
open ConcreteF.JointWindow (UnitVector Across)
open ConcreteF.Confine (share weight_law weight_unit weight_drift)
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ExplicitCurve (H Size)
variable {t r : ℕ} {η : ℝ}

def mapAt (x : ℕ) (j : Option (Index (depth x))) : Posn Ground :=
  j.elim 1 (fun k => (candidate k).chart)

theorem before (big : primeP ≤ x) : x ≤ fullDepth x :=
  ((jump 130).grows _).trans ((Nat.le_add_right _ 2).trans
    ((prices big).2.2.1.trans (prices big).2.2.2.1))

theorem ready (big : primeP ≤ x) (j : Index (depth x)) :
    (candidate j).Short (clock x) := by
  obtain ⟨a,b,c,d⟩ := candidate_short j
  have up : depth x+1 ≤ clock x := (Nat.add_le_add le_rfl (by decide : 1 ≤ 3)).trans (prices big).1
  exact ⟨opSet_mono _ up a,opSet_mono _ up b,opSet_mono _ up c,opSet_mono _ up d⟩

theorem chart_bound (big : primeP ≤ x) (j : Option (Index (depth x))) :
    small omegaK (fullDepth x) (mapAt x j) := by
  cases j with
  | none => exact small.one _ _
  | some i => exact ((candidate i).short (ready big i)).mono ((prices big).2.2.1.trans (prices big).2.2.2.1)

theorem one_window (core : Core T) (K : Size) (big : primeP ≤ p) (le : p ≤ x)
    (room : jump 561 x ≤ actionDepth)
    (early : E (fullDepth x) ≤ t) (low : E t ≤ r) (req : loss t ≤ η) (one : η ≤ 1)
    (both : ∀ j, Window T (fullDepth x) (mapAt x j) r (H 5 K r)
      (loss (fullDepth x)) (loss (E t))) (j : Index (depth x)) :
    ∃ f : T.Point → ℝ, UnitVector T f ∧
      Across T f (Row.motion pole) (sites (E (E r))) (E (E r):ℝ)⁻¹ (K (E (E r))) (2*η) ∧
      mass T.wt (fun i => triangle T (candidate j).chart p i ∧
        f (row T T.core i) < joinLevel (fullDepth x)) ≤ 11*loss (firstDepth x) := by
  have high := big.trans le
  have cx : x ≤ clock x := (jump 130).grows _
  have px := le.trans cx
  have short := ready high j
  have q := prices high
  have up := q.2.2.1.trans q.2.2.2.1
  have cut := (candidate j).certificate core big px short (q.2.2.2.2.2.trans room)
  have b := (big.trans px).trans (Nat.le_add_right _ 2)
  have small := WordEst.inv_mono (Regular.p100 (b.trans q.2.2.1)) q.2.2.2.1
  have s : (candidate j).Short (fullDepth x) := by
    have c := (Nat.le_add_right _ 2).trans up
    exact ⟨opSet_mono _ c short.p,opSet_mono _ c short.k,opSet_mono _ c short.a,opSet_mono _ c short.b⟩
  obtain ⟨f,unit,mv,bad⟩ := combine K (b.trans up) early low req one (candidate j) s
    (both none) (both (some j))
  have fee : loss (fullDepth x) ≤ loss (firstDepth x) := small
  refine ⟨f,unit,mv,(mass_mono T.wt_nn ?_).trans ((mass_or T.wt_nn cut bad).trans
    (by unfold firstDepth at *; linarith only [fee]))⟩
  rintro i ⟨hit,no⟩
  by_cases c : Cert (plane (fullDepth x)) (T.colors i ∘ (candidate j).chart)
  · exact Or.inr ⟨⟨hit.1.mono (plane_mono (le.trans (before high))),c⟩,no⟩
  exact Or.inl ⟨hit,c⟩

#print axioms one_window
end ConcreteF.Windows.PoleWork
