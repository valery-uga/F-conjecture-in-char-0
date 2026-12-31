import ReturnTracks

/-! The second localized direction keeps the same constant-motion tests. -/
open scoped Classical
open ConcreteF.Final ConcreteF.Physical ConcreteF.Motions ConcreteF.TriEnergy
open ConcreteF.TriEnergy.Residual.FixedField
open ConcreteF.TriEnergy.Signed (atCore workPrecision workError)
open ConcreteF.JointWindow (UnitVector Across)
open ConcreteF.TwoCenter (dilation)
open ConcreteF.LinearChild (loss pos top)
open ExplicitCurve (H E P Size)
noncomputable section
namespace ConcreteF.Windows.Regular
set_option maxHeartbeats 1150000
set_option maxRecDepth 4800
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {T : Table Ground} {p x r s w : ℕ} {τ δ η ρ : ℝ}
  {f : ↥(sites s) → T.Point → ℝ} {g : T.Point → ℝ} {h z : RatFunc Ground}
variable {u b : ℕ} {act : Ground → Posn Ground} {D : Groundˣ → Posn Ground}
  {A : T.Active → Prop} {α β : ℝ}

variable {j : ℕ} (K : Size)

open ConcreteF.SecondChart (Good Bdd gT sec)
variable {a y c : Pt Ground} {j : ℕ}

open Observe
variable {d n l : ℕ}
theorem take_shift (big : primeP ≤ w) (wl : w ≤ l) (nd : n ≤ d)
    (nn : 0 ≤ ρ) (pr : ρ ≤ η)
    (fam : Positive.Family T f (Signed.targets act D (sites s) (loss w) d w) ρ) :
    Positive.Family T f (Positive.singles act (sites s) n l) η :=
  Positive.Family.relax T fam nn pr (fun _ =>
    Finset.Subset.trans (Signed.add_mono _ _ nd (primeP_prime.pos.trans_le big) wl)
      Finset.subset_union_left)

theorem project_retained (big : primeP ≤ w) (wl : w ≤ l) (nd : n ≤ d)
    (nn : 0 ≤ ρ) (pr : ρ ≤ η)
    (fam : Positive.Family T f (retained y c s w d) ρ)
    (side : D = dilation (sec y) ∨ D = parentRow y c) :
    Positive.Family T f (Signed.targets (Row.motion (sec c-sec y)) D (sites s) (loss l) n l) η := by
  refine Positive.Family.relax T fam nn pr (fun i => Finset.union_subset_union
    (Signed.add_mono _ _ nd (primeP_prime.pos.trans_le big) wl) ?_)
  intro x hx
  obtain ⟨a,m,win,rfl⟩ := Signed.extMul_mem.mp hx
  have mem : D a ∈ Signed.extMul D {i.val} (loss w) d :=
    Signed.extMul_mem.mpr ⟨a,opSet_mono _ nd m,
      fun v hv => (win v hv).trans (WordEst.inv_mono (p100 big) wl),rfl⟩
  rcases side with rfl|rfl
  · exact Finset.mem_union_left _ mem
  · exact Finset.mem_union_right _ mem

#print axioms project_retained
end ConcreteF.Windows.Regular
