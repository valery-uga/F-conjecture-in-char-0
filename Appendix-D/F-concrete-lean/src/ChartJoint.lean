import ChartTable
import ChartSelection
import CommonDraw

/-!
# Applying the finite charts to the same global placement as the upper bound

Only positive-weight indices are used to select an ordered triple. All
motion and arithmetic bounds are uniform in the index of the triple, even
for triples which never get selected. This separates the choice of the
list from the proof that it controls the required colors.
-/

open scoped Classical
open RationalSections RationalSections.LabelHeight RationalSections.Rooted
open RationalSections.Compactness
open ConcreteF.SecondChart ConcreteF.Motions
noncomputable section
namespace ConcreteF.Final.Joint
variable {I V O k : Type*} [Fintype I] [Fintype V] [CommRing O] [Field k]
    {R : V → Type*} [∀ v, CommRing (R v)] [∀ v, Nontrivial (R v)]
    {G : QuotientLift O k (∀ v, R v)} {L : ∀ v, QuotientLift O k (R v)}
    {w : k} {d : ℕ} {S : Finset (RatFunc k)} {z : O}
    {wt : I → ℝ} {W : V → I → ℝ} {χ : I → RatFunc k → Fin 4} {e : V → ℝ}

variable (j : Joint G L w d S wt χ W e)
include j

omit [∀ v, Nontrivial (R v)] in
theorem bdd_global (ez : RatFunc.C (G.emb z) ∈ opSet w d)
    (m : ∀ v, Mat3 (R v)) (i : Hesse) :
    Bdd w (d+5) (globalPt G z m i) :=
  small_draw (M := G.emb.mapMatrix (liftMatrix G m)) ez (liftMatrix_small j.global_small m) i

omit [∀ v, Nontrivial (R v)] in
theorem globalPole_mem (ez : RatFunc.C (G.emb z) ∈ opSet w d)
    (m : ∀ v, Mat3 (R v)) (t : TripleIndex) :
    RatFunc.C (globalPole G z t m) ∈ opSet w (d+8) :=
  pole_mem (j.bdd_global ez m t.val.1) (j.bdd_global ez m t.val.2.1)
    (j.bdd_global ez m t.val.2.2)

variable [Nonempty V]

theorem chart_good (hz : (G.emb z)^3 = 1) (ne : G.emb z ≠ 1)
    (a : JointDraw (fun v => (L v).red z)) (t : TripleIndex) :
    let X := globalPt G z (fun u => (a u).val)
    Good (X t.val.1) (X t.val.2.1) (X t.val.2.2) :=
  globalPt_good j.same j.red (Nine.quadratic hz ne) (fun v => (a v).property) t

theorem chart_small (hz : (G.emb z)^3 = 1) (ne : G.emb z ≠ 1)
    (ez : RatFunc.C (G.emb z) ∈ opSet w d)
    (a : JointDraw (fun v => (L v).red z)) (t : TripleIndex) :
    let h := j.chart_good hz ne a t
    small w (d+10) (gT h) ∧ small w (d+8) (aT h) ∧
      small w (d+12) (dT h).toEquiv ∧ refSet (dT h) ⊆ opSet w (d+15) := by
  let h := j.chart_good hz ne a t
  have m := j.bdd_global ez (fun u => (a u).val)
  have hx := m t.val.1
  have hy := m t.val.2.1
  have hz' := m t.val.2.2
  exact ⟨small_gT h hx hy hz',small_aT h hy hz',small_dT h hx hy hz',
    ref_subset (dT_X_mem h hx hy hz')⟩

theorem select_chart (hz : (G.emb z)^3 = 1) (ne : G.emb z ≠ 1)
    (ez : RatFunc.C (G.emb z) ∈ opSet w d)
    (inc : opSet w (d+14) ⊆ S)
    (a : JointDraw (fun v => (L v).red z)) (i : I) (hi : 0 < wt i)
    (odd : Blocks.parity (χ i ∘ marksOf G L z a)) :
    ∃ t : TripleIndex,
      OnTriple (χ i) (globalPt G z (fun u => (a u).val)) t ∧
      seen {0,1,RatFunc.X} (χ i ∘ gT (j.chart_good hz ne a t)) ∧
      (χ i ∘ gT (j.chart_good hz ne a t))
        (displaced (globalPole G z t (fun u => (a u).val))) =
        (χ i ∘ gT (j.chart_good hz ne a t)) RatFunc.X := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have hm := liftMatrix_retained j.same j.red (m := fun u => (a u).val) (a v).property
  obtain ⟨t,g⟩ := select_ops j.law j.nonneg hz ne hm inc ez
    (liftMatrix_small j.global_small (fun u => (a u).val)) i hi odd
  exact ⟨t,g,Ordered.normalized g,Ordered.displaced_color g⟩

theorem reference_mass (hz : (G.emb z)^3 = 1) (ne : G.emb z ≠ 1)
    (ez : RatFunc.C (G.emb z) ∈ opSet w d)
    (inc : opSet w (d+15) ⊆ S)
    (a : JointDraw (fun v => (L v).red z)) (t : TripleIndex) :
    let h := j.chart_good hz ne a t
    mass wt (fun i => seen (refSet (dT h)) (χ i)) = 1 := by
  obtain ⟨_,_,sd,m⟩ := j.chart_small hz ne ez a t
  exact ref_mass sd j.law (m.trans inc)

#print axioms chart_good
#print axioms chart_small
#print axioms select_chart
#print axioms reference_mass

end ConcreteF.Final.Joint
