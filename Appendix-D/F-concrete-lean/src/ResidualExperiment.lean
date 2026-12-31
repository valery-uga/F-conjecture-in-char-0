import ResidualProgram
import VecTreePair

/-!
# The row and horizontal arithmetic theorems from bounded list programs

Both use the same construction. A horizontal experiment can test
an additional predicate of the returned scalar law. The one-draw
coupling to a target is given explicitly and has zero exceptional mass.
-/
open scoped Classical NumberField
open NumberField RationalSections ExplicitCurve MeasureTheory
open ConcreteF.CRT ConcreteF.CRT.Lattice
open ConcreteF.Final ConcreteF.TriEnergy.Tree
open ConcreteF.TriEnergy.Residual.Cyclic
noncomputable section
namespace ConcreteF.TriEnergy.Residual.FixedField.Program
set_option exponentiation.threshold 2048
set_option maxRecDepth 4700
set_option maxHeartbeats 2200000
attribute [local irreducible] ConcreteF.dimD ConcreteF.primeP

variable {P : Finset Place} {I J X Y : Type} [Fintype I] [Nonempty I] [Fintype X]
    {o : Offer Groundˣ J} {pairs : Finset (Ground × Ground)} {t : ℝ} {C e : ℕ}
    (p : Program P I X o pairs t C) {Q : ScalarLaw omegaK e t → Prop}

def Valid (p : Program P I X o pairs t C) (Q : ScalarLaw omegaK e t → Prop) :=
  ∀ (r : Fin p.rounds) (g : p.Exps) (q : ScalarLaw omegaK e t),
    Atomic (p.data r).pool.sample (p.draw g) (scalar q) → Q q

omit [Nonempty I] in
theorem nonzero : 0 < p.rounds := by
  by_contra! h
  have enough := p.enough
  rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,zero_mul] at enough
  exact not_lt_of_ge zero_le_one enough

def calls (i : ℕ) : I → J :=
  if h : i < p.rounds then p.call ⟨i,h⟩ else p.call ⟨0,p.nonzero⟩

def plan (depth : supportDepth C ≤ e) (valid : p.Valid Q) :
    MeasuredPlan p.scale p.G C I o pairs Q where
  wide := (tolerable p.big p.pos p.tol).1
  rounds := p.rounds
  enough := p.enough
  count := p.count
  rho i := (p.ref i).law
  prob _ := inferInstance
  finite := p.samples
  call := p.calls
  data := by
    intro i hi
    let r : Fin p.rounds := ⟨i,hi⟩
    have u : p.ref i = (p.data r).old := (p.source r).symm
    have v : p.ref (i+1) = (p.data r).next := (p.target r).symm
    rw [u,v,(p.data r).next_law]
    simp only [calls,dif_pos hi]
    exact (p.stages r).allocate (p.checks depth r) p.pos.le p.small (valid r)

variable [Fintype Y]

theorem experiment (depth : supportDepth C ≤ e) (valid : p.Valid Q)
    (T : Table Ground) (w : Y → ℝ) (hw : ∀ i, 0 ≤ w i)
    (m c l u : Y → Ground) (hp : ∀ i, (l i,u i) ∈ pairs)
    {d : ℝ} (hd : (pairs.card:ℝ) ≤ d) :
    Experiment T w m c l u o d Q := by
  let _ : Countable Ground := OneField.countable
  exact (p.plan depth valid).experiment T w hw m c l u hp hd p.pos

include p in
theorem rows (depth : supportDepth C ≤ e)
    (T : Table Ground) (w : Y → ℝ) (hw : ∀ i, 0 ≤ w i)
    (m c l u : Y → Ground) (hp : ∀ i, (l i,u i) ∈ pairs)
    {d : ℝ} (hd : (pairs.card:ℝ) ≤ d) :
    RowArithmetic T w m c l u o omegaK e t d :=
  (p.experiment (Q := fun _ => True) depth (fun _ _ _ _ => trivial) T w hw m c l u hp hd).drop

theorem coupling (r : Fin p.rounds) (g : p.Exps) (q : ScalarLaw omegaK e t)
    (h : Atomic (p.data r).pool.sample (p.draw g) (scalar q)) (good : Ground → X → Prop)
    (hit : ∀ b x, x ∈ (p.data r).pool.carrierAt b → good (p.draw g x) b) :
    Nonempty (Coupling q.p (p.data r).w (fun a b => good a.val b) t) := by
  rw [(p.data r).pool.sample_eq] at h
  exact h.coupling (p.data r).valid (p.scale.fibers _) p.pos.le good (fun b =>
    ((p.data r).pool.conditional_supported b).mono (hit b))

variable (p : Program P I X o {(1,0)} t C)

theorem horizontal (depth : supportDepth C ≤ e) (valid : p.Valid Q) (T : Table Ground) :
    PairExperiment T o Q :=
  p.experiment depth valid T pairWeight pairWeight_law.nn (pairM Ground) (pairC Ground)
    _ _ (fun _ => Finset.mem_singleton_self _) (by simp)

#print axioms rows
#print axioms horizontal
#print axioms coupling
end ConcreteF.TriEnergy.Residual.FixedField.Program
