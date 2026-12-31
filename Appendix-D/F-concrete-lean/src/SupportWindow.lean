import TransverseCost
import LocalizationProblem

/-!
# Line motion and transverse exclusion on the chosen Hesse event

For each retained draw and triple we construct the joint line witness.
The second estimate holds for arbitrary pairs of functions. Among the
two translation directions only their sum needs to be linear.
-/
open scoped Classical
open ExplicitCurve (E P)
open RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.BranchGeometry
open ConcreteF.JointWindow (Across UnitVector)
open ConcreteF.TriEnergy.Residual.FixedField (sites width)
open ConcreteF.TriEnergy.Signed (atCore)
noncomputable section
namespace ConcreteF.Windows.Second

set_option maxHeartbeats 1050000
set_option maxRecDepth 4400
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

variable {T : Table Ground} {x y : ℕ} {a : First T x} (b : Second a y)
    (p : b.scales.Draw) (t : TripleIndex)

theorem location_short : b.location p t ∈ opSet omegaK (b.seedDepth+2) :=
  (b.scales.global_short p t.val.2.1).sec_mem

theorem location_linear : isSection (b.location p t) := ⟨_,_,rfl⟩

def named (c : Fin 4) (i : T.Active) := b.fromSide p t i ∧ T.colors i (b.location p t) = c

theorem negative {d : ℕ} (early : b.seedDepth+2 ≤ d) (later : d+2 ≤ b.boardDepth)
    {h : RatFunc Ground} (short : h ∈ opSet omegaK d) (linear : isSection h)
    (off : ¬runs 0 (b.side p t) h) (c : Fin 4) :
    Transverse.Avoid T (b.named p t c) (b.location p t) h c d := by
  refine Transverse.of_line off (base_runs _ _) (b.location_linear p t) linear
    (opSet_mono _ early (b.location_short p t)) short (fun _ i => i.2) ?_
  intro i h v hv lin color
  exact h.1.2 v (opSet_mono _ later hv) lin (.inl (color.trans h.2.symm))

theorem transverse {m s : ℕ} {β τ : ℝ} {q r : RatFunc Ground} {f g : T.Point → ℝ}
    (big : primeP ≤ m) (fine : E m ≤ s) (early : b.seedDepth ≤ E (E s))
    (later : E (E s)+4 ≤ b.boardDepth)
    (bp : (m:ℝ)⁻¹ ≤ β) (b1 : β ≤ 1) (tp : (m:ℝ)⁻¹ ≤ τ) (t1 : τ ≤ 1)
    (short : q+r ∈ opSet omegaK (E (E s)+2)) (linear : isSection (q+r))
    (off : ¬runs 0 (b.side p t) (q+r)) (hf : UnitVector T f) (hg : UnitVector T g)
    (df : Across T f (Row.motion q) (sites s) (width s) (E (E (E s))) ((E m:ℝ)⁻¹))
    (dg : Across T g (Row.motion r) (sites s) (width s) (E (E (E s))) ((E m:ℝ)⁻¹)) :
    mass T.wt (fun i => b.fromSide p t i ∧ τ ≤ atCore T f i ∧ τ ≤ atCore T g i) ≤ 8*β := by
  let F := fun c i => b.named p t c i ∧ τ ≤ atCore T f i ∧ τ ≤ atCore T g i
  have each (c) : mass T.wt (F c) ≤ 2*β :=
    Transverse.actual big fine bp b1 tp t1
      (b.negative p t (Nat.add_le_add_right early 2) later short linear off c) hf hg df dg
  refine le_trans (mass_mono T.wt_nn ?_) ((mass_exists_le _ T.wt_nn F).trans ?_)
  · exact fun _ i => ⟨_,⟨i.1,rfl⟩,i.2⟩
  refine (Finset.sum_le_sum (fun c _ => each c)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num
  ring

variable {b p t}

/-- One may restrict the outstanding estimate to the enriched event
where the simultaneous line witness is above its coverage threshold. -/
def HighFailure (z : b.BranchLists p t) (w : b.LineTest p t) (i : T.Active) :=
  b.enriched p t i ∧ z.sideFailure i ∧ Support.level b.clock ≤ w.f (row T T.core i)

theorem LineTest.reduce (z : b.BranchLists p t) (w : b.LineTest p t)
    (fixed : mass T.wt (HighFailure z w) ≤ localLoss/4) :
    mass T.wt (fun i => b.enriched p t i ∧ z.sideFailure i) ≤ localLoss/2 := by
  refine le_trans (mass_mono T.wt_nn ?_) ((mass_or T.wt_nn w.cover fixed).trans_eq (by ring))
  rintro i ⟨copy,fail⟩
  rcases lt_or_ge (w.f (row T T.core i)) (Support.level b.clock) with lo|hi
  · exact .inl ⟨fail.2.1,copy,lo⟩
  exact .inr ⟨copy,fail,hi⟩

theorem with_line (core : Core T) (z : b.BranchLists p t)
    (test : ∀ w : b.LineTest p t, mass T.wt (HighFailure z w) ≤ localLoss/4) :
    mass T.wt (fun i => b.enriched p t i ∧ z.sideFailure i) ≤ localLoss/2 := by
  obtain ⟨w⟩ := b.line_test core p t
  exact LineTest.reduce z w (test w)

#print axioms negative
#print axioms transverse
#print axioms with_line
end ConcreteF.Windows.Second
