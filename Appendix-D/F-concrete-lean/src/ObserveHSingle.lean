import ObserveHHit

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


theorem Named.single (h : Named D star) (p : Profiles D s i e)
    (supp : supported D U) (norm : ∑ j, sqNorm T (D j).f ≤ 1)
    (r : Rates s i e a L m n M H K) (core : Core T) (within : U ⊆ T.expand omegaK actionDepth)
    (g : Grid (E (s.B (i+1))) M) (j : Fin M) :
    mass (density D U) (fun b => eventAt D U star b ∧
      color D U (fun _ => test star (g.value j)) b ≠ 1) ≤ 32*a := by
  have fits (k) := in_test (s.big _) ((p.p k).motion.2 i p.lt).2.1 g j star
  have ft (k) : test star (g.value j) - (D k).x 0 ∈ (D k).tests s i := by
    rw [h.first]
    exact inside p r.base k (by rw [h.lin]; exact (fits k).2.1)
  have fl (k) : left star (g.value j) - (D k).x 1 ∈ (D k).tests s i := by
    rw [h.second]
    exact inside p r.base k (by rw [h.lin]; exact (fits k).2.2.1)
  have fr (k) : right star (g.value j) - (D k).x 2 ∈ (D k).tests s i := by
    rw [h.third]
    exact inside p r.base k (by rw [h.lin]; exact (fits k).2.2.2)
  exact Fluct.horizontal_test _ (density_nn _ _) ((density_total supp).trans_le norm) r.pos
    (h.clean p supp norm r core within) (fun c => at_color p supp norm r 0 c _ ft)
    (at_color p supp norm r 1 2 _ fl) (at_color p supp norm r 2 3 _ fr)
    (h.hit_at p r core within g j ft fl fr)

#print axioms Named.single
end ConcreteF.Windows.Observe.Horizontal
