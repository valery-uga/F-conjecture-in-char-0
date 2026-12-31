import CRTLatticeGenerators

/-!
# All rounds with a common generator index, cell scale and support bound

The aggregate index size costs one E step. The lattice and the transformed
sample supports use three more. The environment of the individual design
is read only after these shared choices have been made.
-/
open scoped Classical NumberField
open NumberField ExplicitCurve
open ConcreteF.TriEnergy.Residual
open ConcreteF.TriEnergy.Residual.Reservation (GridChecks)
noncomputable section
namespace ConcreteF.CRT.Lattice
set_option exponentiation.threshold 2048
set_option maxRecDepth 4300
set_option maxHeartbeats 1700000
attribute [local irreducible] ConcreteF.dimD ConcreteF.primeP

variable {P : Finset Place} {R I X : Type} [Fintype X]
    {pairs : Finset (Ground × Ground)} {t : ℝ}
    {B C N e : ℕ}

theorem DesignCaps.mono {S : I → Finset Groundˣ} {D : GroundDesign P S pairs X t}
    (h : DesignCaps D C) (cb : C ≤ B) : DesignCaps D B := by
  have inc : (C:ℝ) ≤ B := Nat.cast_le.mpr cb
  have dec := inv_anti₀ (budget_pos h.big) inc
  exact ⟨h.big.trans cb, dec.trans h.tol, dec.trans h.δ,
    fun i => dec.trans (h.oldA i), fun i => dec.trans (h.oldF i),
    fun l i => dec.trans (h.ballA l i), fun l i => dec.trans (h.ballF l i),
    fun x hx => (h.domain x hx).mono inc,
    h.integral,fun b hb => ⟨((h.coeff b hb).1).mono inc, ((h.coeff b hb).2).mono inc⟩,
    h.support,fun i a => (h.inverse i a).mono inc⟩

variable [Fintype R] [Fintype I]
    {S : R → I → Finset Groundˣ} (D : ∀ r, GroundDesign P (S r) pairs X t)
    (T : ∀ r, (D r).mesh.Net)
    (bounds : CommonBounds D T C) (hN : N ≤ C)

def commonGrid : GridControl (E C) (generators D T) N := by
  have up : (C:ℝ) ≤ E C := Nat.cast_le.mpr (E.grows _)
  refine gridControl bounds.sat (bounds.big.trans (E.grows C))
    (fun v hv => (bounds.cap v hv).trans (E.grows C))
    (generators D T) (generator_count D T bounds) (hN.trans (E.grows C)) ?_
  intro l
  obtain ⟨a,b⟩ := generator_cost D T bounds l
  exact ⟨a.mono up,b.mono up⟩

def commonScale : Scale (Idele P) (Space P) Ground :=
  let U := commonGrid D T bounds hN
  scale P U.hm U.hn U.suit

def commonChecks (depth : E (E (E (E C))) ≤ e) (i : R) :
    GridChecks (D i) omegaK e (commonScale D T bounds hN) (generators D T) N :=
  compileGrid (D i) (commonGrid D T bounds hN) ((bounds.data i).mono (E.grows C))
    (T i) (generator_mesh D T i) (generator_mask D T i) depth

#print axioms commonGrid
#print axioms commonScale
#print axioms commonChecks
end ConcreteF.CRT.Lattice
