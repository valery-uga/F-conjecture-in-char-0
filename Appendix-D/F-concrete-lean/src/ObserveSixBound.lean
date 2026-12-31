import ObserveBundle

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
open ConcreteF.TriEnergy.Residual.FixedField (sites)
namespace Profiles
variable (p : Profiles C s i e)

theorem six_bound (supp : supported C U) (norm : ∑ j, sqNorm T (C j).f ≤ 1)
    (b : Precision s i m n M e L) (x y z : J → Fin 3)
    (tr : ∀ j, transverse ((C j).x (x j) - (C j).x (y j)) ((C j).x (z j) - (C j).x (y j)))
    {a : ℝ} (ha : 0 < a) (hH : 4 ≤ H) (hk : 0 < K)
    (hm : 100 ≤ (H:ℝ)*a^7) (hn : 80*(H:ℝ)^3 ≤ K)
    (hl : 0 ≤ L) (tiny : L ≤ 1/(100*(H:ℝ)^3))
    (hb : H ≤ s.B (i+1)) (kb : K ≤ s.B (i+1))
    (le : matrixDepth (s.B (i+1)) H M ≤ s.request i)
    (core : Core T) (within : U ⊆ T.expand omegaK actionDepth)
    (room : s.D i + Experiment.size (matrixDepth (s.B (i+1)) H M) H M + 4 ≤ actionDepth) :
    mass (density C U) (Fluct.six (p.atSlot U y) (p.atSlot U z) (p.atSlot U x) a) < a := by
  have big := s.big (i+1)
  have h := fun j => (p.p j).motion.2 i p.lt
  let d : Designs C (s.B (i+1)) H M (fun j => (C j).x (x j))
      (fun j => (C j).x (y j)) (fun j => (C j).x (z j)) :=
    fun j => Classical.choice (design big (h j).2.1 hb ((h j).2.2 _) ((h j).2.2 _)
      ((h j).2.2 _) (tr j) _ _)
  have cap := (E.grows (s.request i)).trans ((before _).trans
    ((s.narrow i p.lt).trans (s.base i)))
  have grow := (width_cost ((s.big i).trans (s.base i))).2.2.trans (s.later i p.lt)
  have up : matrixDepth (s.B (i+1)) H M ≤ s.D (i+1)-1 := by omega
  have check := Designs.fits d big b.size kb (fun j => (h j).2.1) le
    (fun _ => box_mono up le_rfl)
  have valid : (Designs.system d).Valid C s i K y z x := by
    refine ⟨fun j => (d j).nz,fun j => (d j).inj,?_,?_,?_,?_⟩
    · intro j t
      exact Fluct.anchor_nonzero _ _ _ _ (d j).off _
    · exact check y _ _ (fun _ => Or.inl rfl) (fun j l => ((d j).rows big l).1)
    · exact check z _ _ (fun _ => Or.inr (.inl rfl)) (fun j l => ((d j).rows big l).2.1)
    exact check x _ _ (fun _ => Or.inr (.inr rfl)) (fun j l => ((d j).rows big l).2.2)
  have rule := (Designs.system d).rule (Designs.budget d b.size kb) core within
    (fun j => (h j).1) room
  exact (Designs.system d).six p supp norm b y z x valid rule ha hH hk hm hn hl tiny

#print axioms six_bound
end Profiles
end ConcreteF.Windows.Observe
