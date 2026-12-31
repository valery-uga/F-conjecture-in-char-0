import ObserveSixBound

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

structure Rates (s : Schedule N) (i : ℕ) (e a L : ℝ) (m n M H K : ℕ) : Prop where
  base : Precision s i m n M e L
  pos : 0 < a
  ramp : 200*(1+a⁻¹)*e ≤ a
  line : 18*L^2/a^2 ≤ a
  rows : 4 ≤ H
  count : 0 < K
  enough : 100 ≤ (H:ℝ)*a^7
  digits : 80*(H:ℝ)^3 ≤ K
  nn : 0 ≤ L
  tiny : L ≤ 1/(100*(H:ℝ)^3)
  row_cap : H ≤ s.B (i+1)
  digit_cap : K ≤ s.B (i+1)
  request : matrixDepth (s.B (i+1)) H M ≤ s.request i
  room : s.D i + Experiment.size (matrixDepth (s.B (i+1)) H M) H M + 4 ≤ actionDepth
  labels : s.D i+(s.D (i+1)+5)+4 ≤ actionDepth

namespace Profiles
variable (p : Profiles C s i e) {a : ℝ}

theorem clean (supp : supported C U) (norm : ∑ j, sqNorm T (C j).f ≤ 1)
    (r : Rates s i e a L m n M H K) (core : Core T) (within : U ⊆ T.expand omegaK actionDepth)
    (x y z : J → Fin 3)
    (tr : ∀ j, transverse ((C j).x (z j) - (C j).x (x j)) ((C j).x (y j) - (C j).x (x j))) :
    mass (density C U) (fun b => Fluct.actual (color C U (fun j => (C j).x (x j)))
      (color C U (fun j => (C j).x (y j))) (color C U (fun j => (C j).x (z j))) b ∧
      ¬ Fluct.ClearColors a (p.atSlot U x) (p.atSlot U y) (p.atSlot U z) b) ≤ 11*a := by
  have h := p.six_bound supp norm r.base z x y tr r.pos r.rows r.count r.enough r.digits
    r.nn r.tiny r.row_cap r.digit_cap r.request core within r.room
  exact p.clear supp norm r.base (lines core within p.lt
    (fun j => ⟨_,(p.p j).motion⟩) r.labels) r.pos r.ramp r.line x y z h.le

#print axioms clean
end Profiles
end ConcreteF.Windows.Observe
