import WalkSelect

/-! Directed recurrence uses positive differences only. Equality of the translated rows gives equality of the shifted colors. -/
open scoped Classical NumberField
open ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy ConcreteF.Physical
open ConcreteF.TriEnergy.Positive (Family)
open ConcreteF.TriEnergy.Signed (atCore)
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.LinearChild (loss pos top)
open ConcreteF.Pencil (frame frameRow frame_colors frame_mass)
open RationalSections.Localization (AllPlaces placeNorm)
open RationalSections.Compactness (Paint)
open ExplicitCurve (E H P Size)
open RatFunc (C X)
noncomputable section
namespace ConcreteF.Windows.Arch.Walk
set_option maxHeartbeats 1100000
set_option maxRecDepth 4800
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
open Regular Observe Observe.Horizontal
variable {T : Table Ground} {p u b s r w x n d j t : ℕ} {τ δ η ρ : ℝ}
    {A B : T.Active → Prop} {m : Posn Ground} {v : AllPlaces Ground} {K : Size}

open NumberField (InfinitePlace)
open ConcreteF.TriEnergy.Residual.FixedField (sites_arch)
variable {ν : InfinitePlace Ground} {c : Ground} {q y : ℕ} {ε θ : ℝ}
variable {a e z h s₀ : ℚ}
open NumberField ConcreteF.CRT ConcreteF.Windows.Arch.Dom
variable {D L M N : ℕ} {i : ℤ}

open scoped BigOperators
variable {k : ℚ} {z₀ : Pair} {m' : ℕ}

variable {f g : ℚ} {χ : R → Fin 4} {Z : Finset ℚ}
variable {l S : ℕ}
open Mesh
open RationalSections.LabelHeight (runs lin sub_const)
open ConcreteF.SecondChart (sec timesX)
variable {c₀ c₁ : ℚ} {U V : Dom.Pair}
open JointWindow (Across)

def trans (Q : R) (j : ℕ) := translation ((j:R)*Q)

def visit (T : Table Ground) (A : T.Active → Prop) (M : ℕ) (Q : R) (i : T.Active) :=
  ∃ k, 0 < k ∧ k < M ∧ ∃ j, A j ∧ ∀ z, T.colors i (z+(k:R)*Q) = T.colors j z

theorem collision {i j : T.Active} {Q : R} {a b : Fin M} (lt : b < a)
    (eq : T.act (trans Q a.val)⁻¹ (row T T.core i) = T.act (trans Q b.val)⁻¹ (row T T.core j))
    (on : A j) : visit T A M Q i := by
  have le : b.val < a.val := lt
  refine ⟨a.val-b.val,by omega,by omega,j,on,?_⟩
  intro z
  have h := congrArg (fun t => T.read t (z-(b.val:R)*Q)) eq
  rw [T.read_pull,T.read_pull,trans,trans,translation_apply,translation_apply,
    show (b.val:R)*Q+(z-b.val*Q) = z by ring,show (a.val:R)*Q+(z-b.val*Q) = z+((a.val-b.val:ℕ):R)*Q by
      rw [Nat.cast_sub le.le]; ring] at h
  exact h

theorem directed {Q : R} (hm : 0 < M)
    {f : T.Point → ℝ} (fin : FiniteVec T f) (norm : rootNorm T f ≤ 1)
    (ht : 0 < τ) (move : ∀ j < M, rootNorm T (shift T (trans Q j) f-f) ≤ ε)
    (price : (ε+(Real.sqrt (M:ℝ))⁻¹)^2/τ^2 ≤ δ) (A : T.Active → Prop) :
    mass T.wt (fun i => A i ∧ τ ≤ atCore T f i ∧ ¬visit T A M Q i) ≤ δ := by
  let : Nonempty (Fin M) := ⟨⟨0,hm⟩⟩
  let act := fun j : Fin M => trans Q j.val
  let B := fun i => A i ∧ τ ≤ atCore T f i ∧ ¬visit T A M Q i
  have dis : T.distributed act B := by
    intro a b i j hi hj eq
    rcases lt_trichotomy a b with lt|e|gt
    · exact (hj.2.2 (collision lt eq.symm hi.1)).elim
    · exact e
    exact (hi.2.2 (collision gt eq hj.1)).elim
  have h := recurrence T B act fin norm ht dis (fun a => move _ a.isLt) (fun _ h => h.2.1)
  rw [Fintype.card_fin] at h
  exact h.trans price

#print axioms directed
end ConcreteF.Windows.Arch.Walk

