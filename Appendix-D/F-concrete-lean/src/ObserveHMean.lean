import ObserveHSingle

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


structure Partner (D F : J → Chart T) (star : Bool) : Prop where
  lin : ∀ j, (F j).linear = star
  kind : ∀ j, (F j).starred = star
  first : ∀ j, (F j).x 0 = X
  g : ∀ j, (F j).g = (D j).g
  f : ∀ j, (F j).f = (D j).f

variable {F : J → Chart T}
open ConcreteF.TriEnergy.Tree (equalLaw equalLaw_law)

theorem Partner.sample (h : Partner D F star) (p : Profiles F s i e)
    (supp : supported F U) (norm : ∑ j, sqNorm T (F j).f ≤ 1)
    (r : Rates s i e a L m n M H K) (la : L ≤ a)
    (g : Grid (E (s.B (i+1))) M) :
    wgt (density D U) (fun b => (mass (equalLaw M) (fun j =>
      color D U (fun _ => test star (g.value j)) b = 1) -
        p.atSlot U (fun _ => 0) 1 b)^2) ≤ a^2 := by
  let z := fun (_ : J) (j : Fin M) => test star (g.value j) - X
  have small (k j) : z k j ∈ (F k).tests s i := by
    refine inside p r.base k ?_
    rw [h.lin]
    exact (in_test (s.big _) ((p.p k).motion.2 i p.lt).2.1 g j star).1
  have gen (k j l) (ne : j ≠ l) :
      General (F k).linear (F k).starred (s.request i) (z k l-z k j) := by
    rw [h.lin,h.kind]
    exact general_up (diff_general g star ne) ((Nat.le_add_right _ 2).trans r.base.depth)
  have est := p.mean_rows supp norm r.base.nonneg r.base.unit r.base.msize r.base.nsize
    r.base.num r.base.powers (equalLaw_law r.base.count) (fun _ => le_rfl)
    (inv_nonneg.mpr (Nat.cast_nonneg _)) (r.base.price.trans la)
    (fun _ => (0,1)) z small gen
  have den : density F U = density D U := by funext b; simp only [density,h.f]
  rw [den] at est
  have eq (b : Rows T J U) : Profiles.av F U (equalLaw M) (fun _ => (0,1)) z b =
      mass (equalLaw M) (fun j => color D U (fun _ => test star (g.value j)) b = 1) := by
    simp only [Profiles.av,wgt,mass,event,color,h.g,h.first,z,add_sub_cancel]
  simp only [eq] at est
  exact est

#print axioms Partner.sample
end ConcreteF.Windows.Observe.Horizontal
