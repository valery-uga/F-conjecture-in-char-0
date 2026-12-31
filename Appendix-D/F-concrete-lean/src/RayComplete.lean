import RayCanonical
import BranchRoute

/-!
# Finite completion of a regular side certificate

This is the target implication of Note K §§2–4. It also applies
after every bounded change of chart. Its only hypothesis concerning
the table is Core. No assumption about a law on infinite configurations
or an unspecified threshold is used.
-/
open scoped Classical
open ExplicitCurve (P)
open RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.Physical ConcreteF.Motions ConcreteF.SecondChart
open ConcreteF.RayInitial (unitSize unit_price unit_chart)
open ConcreteF.MoveVertex (repeats tolerance)
noncomputable section
namespace ConcreteF.Windows.Two
set_option maxHeartbeats 1200000
set_option maxRecDepth 4500
variable {T : Table Ground} {m : Posn Ground} {u d r : ℕ}

theorem first_level (u : ℕ) : P (P u) ≤ jump 1 u :=
  (P_le_jump 0 _).trans (((jump 0).mono (P_le_jump 0 _)).trans (jump_twice 0 _))

theorem second_level (hr : 100 ≤ r) (le : r ≤ jump 1 u) :
    unitSize r ≤ jump 2 u :=
  (unit_price hr).trans ((P_le_jump 1 _).trans
    (((jump 1).mono le).trans (jump_twice 1 _)))

theorem ray_level (hr : 100 ≤ r) (le : r ≤ jump 1 u) :
    jump 26 (unitSize r) ≤ jump 27 u :=
  ((jump 26).mono (second_level hr le)).trans
    (jump_comp (by decide : 26 < 27) (by decide : 2 < 27))

theorem ray_input (core : Core T) (hu : 100 ≤ u) (hm : small omegaK u m)
    (ur : u ≤ r) (le : r ≤ jump 1 u) (room : jump 27 u ≤ actionDepth) :
    RayInput T m u r (jump 28 u) := by
  have a := RayStage.prep hu (by decide : 1 < 27)
  have b := RayStage.prep hu (by decide : 27 < 28)
  have input := RayStage.canonical_on_core (hu.trans ur) core (ray_level (hu.trans ur) le) room
  exact from_canonical hm ur (by omega) (by omega) input

theorem request (core : Core T) (large : primeP ≤ u) (hm : small omegaK u m)
    (room : jump 29 u ≤ d) (paid : d ≤ actionDepth) : Request T m u d := by
  have a := Third.standard large
  have h := first_level u
  have c := (unit_chart (a.u100.trans a.ur)).trans (second_level (a.u100.trans a.ur) h)
  have v : jump 27 u ≤ actionDepth :=
    (jump_order (by decide : 27 ≤ 29) u).trans (room.trans paid)
  exact ⟨_,_,jump 28 u,a,c.trans (jump_order (by decide) _),
    (jump_comp (by decide : 7 < 29) (by decide : 28 < 29)).trans room,
    ray_input core a.u100 hm a.ur h v⟩

theorem complete (core : Core T) (large : primeP ≤ u) (hm : small omegaK u m)
    (room : jump 29 u ≤ d) (paid : d ≤ actionDepth) :
    mass T.wt (fun i => Weak (plane u) (T.colors i ∘ m) ∧
      ¬ Cert (plane d) (T.colors i ∘ m)) ≤ localLoss :=
  (request core large hm room paid).complete core hm paid

theorem complete_original (core : Core T) (large : primeP ≤ u)
    (room : jump 29 u ≤ d) (paid : d ≤ actionDepth) :
    mass T.wt (fun i => Weak (plane u) (T.colors i) ∧ ¬Cert (plane d) (T.colors i)) ≤ 1/2^41 :=
  complete core large (small.one _ _) room paid

#print axioms ray_input
#print axioms request
#print axioms complete
#print axioms complete_original
end ConcreteF.Windows.Two
