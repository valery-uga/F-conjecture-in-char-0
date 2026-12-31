import PencilAlgebraWindow
import JointAverage

/-!
# Row centers as a pair of actions on the group table

The same hypotheses on three fixed actions give the transfer conclusion
for all short coefficients at once, including the two coordinate shifts.
-/
open scoped Classical
open ConcreteF.Final ConcreteF.Motions
open ConcreteF.SecondChart (Bdd det)
open ConcreteF.TriEnergy.Signed
open ConcreteF.JointWindow (Pair Near Across)
noncomputable section
namespace ConcreteF.TriEnergy.Pencil
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
set_option exponentiation.threshold 2048
attribute [local irreducible] ConcreteF.dimD ConcreteF.primeP

theorem pair (u v : Ground × Ground) :
    Pair (delta u v) (rowOp v.2 v.1) (rowOp u.2 u.1) :=
  ⟨rowShift_zero _ _, rowShift_add _ _, rowOp_rowShift_conj _ _ _ _,
    fun _ _ h => rowOp_ratio _ _ _ _ h⟩

variable {T : Table Ground} {f : T.Point → ℝ} {S : Places}
    {u v w : Ground × Ground} {d D : ℕ} {ε η : ℝ}

theorem transfer_all (big : primeP ≤ d) (room : d+5 ≤ D) (ne : det u v w ≠ 0)
    (hu : Bdd omegaK d u) (hv : Bdd omegaK d v) (hw : Bdd omegaK d w)
    (eps : 0 ≤ ε) (nonneg : 0 ≤ η) (hf : FiniteVec T f)
    (dilate : Near T f (rowOp u.2 u.1) S ε (D+2) (η/3))
    (left : Across T f (delta u v) S ε (D+2) (η/3))
    (right : Across T f (delta u w) S ε (D+2) (η/3)) :
    ∀ z : Ground × Ground, Bdd omegaK d z →
      Across T f (rowShift z.2 z.1) S (shrink d ε) D η ∧
      Near T f (rowOp z.2 z.1) S (shrink d ε) D η :=
  fun _ hz => transfer big room ne hu hv hw hz eps nonneg hf dilate left right

theorem rowShift_const {k : Type*} [Field k] : rowShift (0:k) 1 = moveConst := by
  funext s
  apply Equiv.Perm.ext
  intro x
  simp [rowShift,rowMap,moveConst]

theorem rowShift_base {k : Type*} [Field k] : rowShift (1:k) 0 = baseShift := by
  funext s
  apply Equiv.Perm.ext
  intro x
  simp [rowShift,rowMap]

theorem axes (all : ∀ z : Ground × Ground, Bdd omegaK d z →
    Across T f (rowShift z.2 z.1) S ε D η ∧ Near T f (rowOp z.2 z.1) S ε D η) :
    Across T f moveConst S ε D η ∧ Across T f baseShift S ε D η ∧
      Near T f (rowOp 0 0) S ε D η := by
  have h0 : RatFunc.C (0:Ground) ∈ opSet omegaK d := by rw [map_zero]; exact opSet_zero _ _
  have h1 : RatFunc.C (1:Ground) ∈ opSet omegaK d := by rw [map_one]; exact opSet_one _ _
  rw [← rowShift_const,← rowShift_base]
  exact ⟨(all (1,0) ⟨h1,h0⟩).1,(all (0,1) ⟨h0,h1⟩).1,(all (0,0) ⟨h0,h0⟩).2⟩

#print axioms pair
#print axioms transfer_all
#print axioms axes
end ConcreteF.TriEnergy.Pencil
