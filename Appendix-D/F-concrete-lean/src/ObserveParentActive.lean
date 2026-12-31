import ObserveParent

/-! The two horizontal experiments on their normalized charts. -/
open scoped Classical
open RatFunc (C X)
open RationalSections.LabelHeight (sub sub_const sub_var)
open ConcreteF.Final ConcreteF.TriEnergy
noncomputable section
namespace ConcreteF.Windows.Observe.Horizontal
set_option maxHeartbeats 850000
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD


open RationalSections.Localization (placeNorm AllPlaces)
open ConcreteF.Motions
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ExplicitCurve (E)
variable {B m : ℕ} {v : AllPlaces Ground} {s : Ground} {star : Bool}
variable {N i M n H K : ℕ} {e a L : ℝ} {s : Schedule N}
    {T : Table Ground} {J : Type} [Fintype J] {D : J → Chart T}
    {U : Finset (Posn Ground)}

open RationalSections.Compactness (Paint)
variable {F : J → Chart T}
open ConcreteF.SecondChart
open RationalSections.LabelHeight
variable {d : J → Face}

theorem Parent.active (h : Parent D d (s.B (i+1))) (p : Profiles D s i e)
    (r : Rates s i e a L m n M H K) (core : Core T) (within : U ⊆ T.expand omegaK actionDepth)
    (u : J → Ground) (dep : ∀ j, C (u j) ∈ opSet omegaK (E (E (s.B (i+1)))))
    (b : Rows T J U) (pos : 0 < density D U b)
    (y : success D d U 1 u b) (z : success D d U 2 u b) (v : success D d U 0 u b) :
    localColor D U b (sec (d b.1).x+C (u b.1)*(d b.1).side) ≠ 0 := by
  have law := (rules core within (fun j => ((p.p j).motion.2 i p.lt).1) r.labels b pos).2
  have le := (E.grows _).trans ((before _).trans ((s.narrow i p.lt).trans (s.base i)))
  have line := r.base.depth
  unfold lineDepth at line
  have cap := (width_cost ((s.big i).trans (s.base i))).2.2.trans (s.later i p.lt)
  have size := (width_cost (s.big (i+1))).2.2.trans (E.grows _)
  have fit : s.B (i+1)+9 ≤ s.D (i+1)+4 := by omega
  have sd := opSet_sub (h.bz b.1).sec_mem (h.by' b.1).sec_mem
  have cp : C (u b.1)*(d b.1).side ∈ opSet omegaK (s.D (i+1)+4) :=
    opSet_mul (opSet_mono _ (by omega) (dep b.1)) (opSet_mono _ (by omega) sd)
  exact Fluct.parent_active (d b.1).good law _
    (opSet_add (opSet_mono _ (by omega) (h.bx b.1).sec_mem) cp)
    (opSet_add (opSet_mono _ (by omega) (h.by' b.1).sec_mem) cp)
    (opSet_add (opSet_mono _ (by omega) (h.bz b.1).sec_mem) cp)
    (opSet_add (opSet_mono _ fit (fourth_mem (h.bx _) (h.by' _) (h.bz _))) cp) y z v

#print axioms Parent.active
end ConcreteF.Windows.Observe.Horizontal
