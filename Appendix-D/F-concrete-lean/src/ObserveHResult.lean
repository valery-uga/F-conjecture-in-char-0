import ObserveHMean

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

variable {F : J → Chart T}
open ConcreteF.TriEnergy.Tree (equalLaw equalLaw_law)

theorem displacement (h : Named D star) (q : Partner D F star)
    (p : Profiles D s i e) (l : Profiles F s i e)
    (supp : supported D U) (norm : ∑ j, sqNorm T (D j).f ≤ 1)
    (r : Rates s i e a L m n M H K) (la : L ≤ a) (one : a ≤ 1)
    (core : Core T) (within : U ⊆ T.expand omegaK actionDepth)
    (u : J → RatFunc Ground) (fit : ∀ j, u j ∈ (F j).tests s i) :
    mass (density D U) (fun b => eventAt D U star b ∧
      color D U (fun j => X + u j) b ≠ 1) ≤ 36*Real.sqrt a := by
  have ss : supported F U := fun j z hz => by rw [q.f]; exact supp j z hz
  have sn : ∑ j, sqNorm T (F j).f ≤ 1 := by simp only [q.f]; exact norm
  obtain ⟨g⟩ := grid_exists (x:=E (s.B (i+1)))
    ((s.big _).trans (E.grows _)) (r.base.size.trans ((E.grows _).trans (ExplicitCurve.P.grows _)))
  have sub := (density_total supp).trans_le norm
  have emp := q.sample l ss sn r la g
  have avg := Fluct.horizontal_mean _ (density_nn _ _) sub (eventAt D U star)
    (equalLaw_law r.base.count) (fun b j => color D U (fun _ => test star (g.value j)) b = 1)
    r.pos.le (h.single p supp norm r core within g) emp
  have cmp := at_color l ss sn r 0 1 (fun j => X+u j)
    (fun j => by rw [q.first,add_sub_cancel_left]; exact fit j)
  have den : density F U = density D U := by funext b; simp only [density,q.f]
  have col : color F U (fun j => X+u j) = color D U (fun j => X+u j) := by
    funext b; simp only [color,q.g]
  rw [den,col] at cmp
  exact Fluct.horizontal_displacement _ (density_nn _ _) sub _ r.pos one
    (fun b => (l.freq_range (fun _ => (0,1)) b).2) avg cmp

#print axioms displacement
end ConcreteF.Windows.Observe.Horizontal
