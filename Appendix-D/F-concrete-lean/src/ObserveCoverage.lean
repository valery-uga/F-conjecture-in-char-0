import ObserveMatrix

/-! The finite measure on the disjoint union of charts used by Note P. -/
open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 800000
set_option maxRecDepth 4400
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {T : Table Ground} {J : Type} [Fintype J]
    {C : J → Chart T} {U : Finset (Posn Ground)} {i N : ℕ} {s : Schedule N} {e : ℝ}
open ConcreteF.TriEnergy.Tree (equalLaw_law)
open ExplicitCurve (E)
variable {m n M : ℕ} {L : ℝ}
open RationalSections.FourShifts
open Fluct (Quartet)
variable {H K : ℕ}
open RatFunc (C)
open ConcreteF.Motions ConcreteF.Fluct.MatrixDepth
variable {d k : ℕ}

namespace Experiment
variable (D : Experiment J H M)

structure Budget (d K : ℕ) : Prop where
  mat : ∀ j, Bounded d (D.z j)
  ratio : ∀ j a, RatFunc.C (D.r j a) ∈ opSet omegaK d
  shift : ∀ j a, RatFunc.C (D.u j a) ∈ opSet omegaK d
  length : K ≤ d

def size (d H M : ℕ) := quadSize d (Fin H) (Fin M) + 7

omit [Fintype J] in
theorem cover (h : D.Budget d K) (j : J) (t : Fluct.Draw (Fin H) (Fin M) K) :
    ((D.z j).perturb (Fluct.delta D.r D.u j t)).covered (opSet omegaK (size d H M)) (D.r j) := by
  have cap : d ≤ quadSize d (Fin H) (Fin M) := by unfold quadSize; omega
  have b := delta_small (h.ratio j) (h.shift j) h.length t
  exact (((h.mat j).mono cap).perturb b).covered fun i =>
    opSet_mono _ (cap.trans (Nat.le_add_right _ 2)) (h.ratio j i)

omit [Fintype J] in
theorem rule (h : D.Budget d K) (core : Core T) (within : U ⊆ T.expand omegaK actionDepth)
    (chart : ∀ j, small omegaK k (C j).g) (cap : k+size d H M+4 ≤ actionDepth) :
    D.Rule C U K := by
  intro b pos
  exact ⟨_,(rules core within chart cap b pos).2,D.cover h b.1⟩

#print axioms rule
end Experiment
end ConcreteF.Windows.Observe
