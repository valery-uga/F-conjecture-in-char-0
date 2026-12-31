import ObserveHGeneral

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

structure Named (D : J → Chart T) (star : Bool) : Prop where
  lin : ∀ j, (D j).linear = false
  first : ∀ j, (D j).x 0 = X
  second : ∀ j, (D j).x 1 = 0
  third : ∀ j, (D j).x 2 = endpoint star

def eventAt (D : J → Chart T) (U : Finset (Posn Ground)) (star : Bool) :=
  Fluct.actual (color D U (fun _ => X)) (color D U (fun _ => 0))
    (color D U (fun _ => endpoint star))

theorem Named.clean (h : Named D star) (p : Profiles D s i e)
    (supp : supported D U) (norm : ∑ j, sqNorm T (D j).f ≤ 1)
    (r : Rates s i e a L m n M H K) (core : Core T) (within : U ⊆ T.expand omegaK actionDepth) :
    mass (density D U) (fun b => eventAt D U star b ∧
      ¬ Fluct.ClearColors a (p.atSlot U (fun _ => 0)) (p.atSlot U (fun _ => 1))
        (p.atSlot U (fun _ => 2)) b) ≤ 11*a := by
  have bound := p.clean supp norm r core within (fun _ => 0) (fun _ => 1) (fun _ => 2)
    (fun j => by rw [h.first,h.second,h.third]; exact triangle star)
  simpa only [h.first,h.second,h.third,eventAt] using bound

theorem at_color (p : Profiles D s i e) (supp : supported D U)
    (norm : ∑ j, sqNorm T (D j).f ≤ 1) (r : Rates s i e a L m n M H K)
    (j : Fin 3) (c : Fin 4) (y : J → RatFunc Ground)
    (fit : ∀ k, y k - (D k).x j ∈ (D k).tests s i) :
    Fluct.Compare (density D U) (p.atSlot U (fun _ => j) c)
      (fun b => color D U y b = c) a := by
  have eq : event D U (fun _ => (j,c)) (fun k => y k - (D k).x j) =
      fun b => color D U y b = c := by
    funext b
    simp only [event,add_sub_cancel]
  rw [←eq]
  exact p.compare supp norm r.base.nonneg r.pos r.ramp _ _ fit

#print axioms Named.clean
end ConcreteF.Windows.Observe.Horizontal
