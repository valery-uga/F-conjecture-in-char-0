import ObserveChildResult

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
variable {G : Rows T J U → Prop} {τ : ℝ}

theorem Parent.all (h : Parent D d (s.B (i+1))) (p : Profiles D s i e)
    (c : Children D d s i e U)
    (supp : supported D U) (norm : ∑ j, sqNorm T (D j).f ≤ 1)
    (r : Rates s i e a L m n M H K) (la : L ≤ a) (one : a ≤ 1)
    (core : Core T) (within : U ⊆ T.expand omegaK actionDepth)
    (inc : ∀ b, G b → old D d U b) (ht : 0 < τ)
    (high : ∀ k b, G b → τ ≤ weightAt (c.full k) U b)
    (g : Grid (E (s.B (i+1))) M) (l : Fin M) (k : Fin 3) :
    mass (density D U) (fun b => G b ∧ ¬event D U (fun _ => (k,k.succ))
      (fun j => C (g.value l)*(d j).side) b) ≤ 17*a + 108*Real.sqrt a/τ^2 := by
  have y (k') := c.bound r la one core within G inc ht k' (high k')
    (fun _ => g.value l) (fun j => c.near r.base g l j k')
  have lower (k') : mass (density D U) (fun b => G b ∧
      ¬success D d U k' (fun _ => g.value l) b) ≤ 17*a + 108*Real.sqrt a/τ^2 := by
    refine (Fluct.weight_down (volume_nn T J U) (f:=weightAt D U)
      (fun b => h.unit b.1 _) _).trans ((y k').trans ?_)
    have l' : 0 ≤ Real.sqrt a/τ^2 := by positivity
    have z := r.pos
    simp only [mul_div_assoc]
    linarith only [l',z]
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by revert k; decide) with rfl|rfl|rfl
  · have z := h.single p c supp norm r la one core within inc ht high g l
    simp only [event,h.x]; exact z
  · refine (mass_mono (density_nn D U) ?_).trans (lower 1)
    rintro b ⟨b1,b2⟩
    refine ⟨b1,fun a => b2 ?_⟩
    simp only [event,h.y]
    exact a
  refine (mass_mono (density_nn D U) ?_).trans (lower 2)
  rintro b ⟨b1,b2⟩
  refine ⟨b1,fun a => b2 ?_⟩
  simp only [event,h.z]
  exact a

#print axioms Parent.all
end ConcreteF.Windows.Observe.Horizontal
