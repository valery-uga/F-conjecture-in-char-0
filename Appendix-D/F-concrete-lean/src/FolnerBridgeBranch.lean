import FolnerBridgeStages
import NetConclusion

/-!
# Choosing the actual ordered triples on the protected rows

The assigned events include the incoming-boundary condition. A single
extra allowance pays for removing these rows from all the triples of
a placement together. The geometric assertion used here is an estimate
for color tests only, before changing any positions in the table.
-/
open scoped Classical
open RationalSections RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.Motions ConcreteF.SecondChart
noncomputable section
namespace ConcreteF

namespace Physical
variable {k : Type*} [Field k] {T : Table k} {w : k} {d : ℕ}
  {x y z : Pt k} {h : Good x y z}

/-- Named tricoloring and a geometric branch, with no group-position
restriction. The support test may include any supplementary probes. -/
def Case (T : Table k) (h : Good x y z) (C B' : Finset (RatFunc k))
    (support : T.Active → Prop) (i : T.Active) :=
  Ordered (T.colors i) x y z ∧ Cert C (T.colors i ∘ gT h) ∧
    (support i ∨ Cert B' (T.colors i ∘ aT h))

/-- Incoming positions work simultaneously for all the required moves. -/
def Piece (T : Table k) (w : k) (d : ℕ) (h : Good x y z)
    (C B' : Finset (RatFunc k)) (support : T.Active → Prop) (i : T.Active) :=
  i.1.val ∈ T.safeIn w d ∧ Case T h C B' support i

theorem case_branch (T : Table k) (ha : small w d (aT h))
    (C B' : Finset (RatFunc k)) (support : T.Active → Prop) :
    Branch T w d h C B' (Piece T w d h C B' support) support where
  safe _ hi := hi.1
  ordered _ hi := hi.2.1
  child _ hi := hi.2.2.1
  regular _ hi hn := by
    have p := hi.2.2.2.resolve_left hn
    refine ⟨B'.image (aT h),p.of_pull ha (fun _ h' => Finset.mem_image_of_mem _ h'),?_⟩
    intro u hu
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hu
    change (aT h).symm ((aT h) v) ∈ _
    rwa [Equiv.symm_apply_apply]

theorem candidates_of_cases (T : Table k) (w : k) (d : ℕ)
    (O : T.Active → Prop) (cases : TripleIndex → T.Active → Prop)
    (loss : mass T.wt (fun i => O i ∧ ¬∃ t, cases t i) ≤ allowance)
    (bound : mass T.wt (fun i => O i ∧ i.1.val ∉ T.safeIn w d) ≤ allowance) :
    Candidates T.wt O (fun t i => i.1.val ∈ T.safeIn w d ∧ cases t i) := by
  unfold Candidates
  refine le_trans (mass_mono T.wt_nn ?_) ((mass_or T.wt_nn loss bound).trans_eq (by ring))
  rintro i ⟨o,no⟩
  by_cases hs : i.1.val ∈ T.safeIn w d
  · exact Or.inl ⟨o,fun h => by obtain ⟨t,ht⟩ := h; exact no ⟨t,hs,ht⟩⟩
  exact Or.inr ⟨o,hs⟩

end Physical

open Physical
namespace Final.Joint

variable {k V O : Type*} [Field k] [Fintype V] [Nonempty V] [CommRing O]
    {T : Table k} {w : k} {b d : ℕ}
    {R : V → Type*} [∀ v, CommRing (R v)] [∀ v, Nontrivial (R v)]
    {G : QuotientLift O k (∀ v, R v)} {L : ∀ v, QuotientLift O k (R v)}
    {z : O} {W : V → T.Active → ℝ} {e : V → ℝ}
    (j : Joint G L w b (opSet w d) T.wt T.colors W e)
    (hz : (G.emb z)^3 = 1) (ne : G.emb z ≠ 1)
    (ez : RatFunc.C (G.emb z) ∈ opSet w b)

include j hz ne ez

theorem assigned (test : T.tests w d) (hb : T.Boundary w d) (hd : 2^32 ≤ d)
    (C B' : Finset (RatFunc k)) (a : JointDraw (fun v => (L v).red z))
    (support : TripleIndex → T.Active → Prop)
    (loss : mass T.wt (fun i => drawOdd G L z T.colors a i ∧
      ¬∃ t, Case T (j.chart_good hz ne a t) C B' (support t) i) ≤ allowance) :
    Candidates T.wt (drawOdd G L z T.colors a)
      (fun t => Piece T w d (j.chart_good hz ne a t) C B' (support t)) := by
  apply candidates_of_cases T w d _ _ loss
  obtain ⟨v⟩ := ‹Nonempty V›
  have hm := liftMatrix_retained j.same j.red (m := fun u => (a u).val) (a v).property
  exact (hb.odd_in test (by omega) hz ne hm (j.lifted_mem ez _)).trans (boundary_price hd)

/-- The regular case is checked by mapping its certificate back from
the earlier list. No membership in the F-cone is used here. -/
theorem assigned_branch (room : b+8 ≤ d)
    (C B' : Finset (RatFunc k)) (a : JointDraw (fun v => (L v).red z))
    (t : TripleIndex) (support : T.Active → Prop) :
    Branch T w d (j.chart_good hz ne a t) C B'
      (Piece T w d (j.chart_good hz ne a t) C B' support) support :=
  case_branch T ((j.chart_small hz ne ez a t).2.1.mono room) C B' support

#print axioms assigned
#print axioms assigned_branch
end Final.Joint
end ConcreteF
