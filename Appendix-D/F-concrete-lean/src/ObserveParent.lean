import ObserveChildren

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

theorem Face.independent (l : Face) :
    transverse (sec l.z - sec l.x) (sec l.y - sec l.x) := by
  refine ⟨sub_ne_zero.mpr l.good.sec_ne.1.symm,?_⟩
  intro c eq
  have ne : 1-c ≠ 0 := by
    intro h
    rw [←sub_eq_zero.mp h,map_one,one_mul] at eq
    exact l.good.sec_ne.2.2 (sub_left_inj.mp eq)
  apply ManyPole.not_on l.good
  refine ⟨(1-c)⁻¹,?_⟩
  rw [map_inv₀,←sub_eq_iff_eq_add']
  have h := (map_ne_zero C).mpr ne
  apply mul_left_cancel₀ h
  rw [mul_inv_cancel_left₀ h,map_sub,map_one]
  linear_combination -eq

structure Parent (D : J → Chart T) (d : J → Face) (B : ℕ) : Prop where
  lin : ∀ j, (D j).linear = true
  plain : ∀ j, (D j).starred = false
  x : ∀ j, (D j).x 0 = sec (d j).x
  y : ∀ j, (D j).x 1 = sec (d j).y
  z : ∀ j, (D j).x 2 = sec (d j).z
  bx : ∀ j, Bdd omegaK B (d j).x
  by' : ∀ j, Bdd omegaK B (d j).y
  bz : ∀ j, Bdd omegaK B (d j).z
  unit : ∀ j u, (D j).f u ∈ Set.Icc (0:ℝ) 1

def onFace (D : J → Chart T) (d : J → Face) (U : Finset (Posn Ground)) :=
  Fluct.actual (color D U (fun j => sec (d j).x)) (color D U (fun j => sec (d j).y))
    (color D U (fun j => sec (d j).z))

theorem Parent.clean (h : Parent D d B) (p : Profiles D s i e)
    (supp : supported D U) (norm : ∑ j, sqNorm T (D j).f ≤ 1)
    (r : Rates s i e a L m n M H K) (core : Core T) (within : U ⊆ T.expand omegaK actionDepth) :
    mass (density D U) (fun b => onFace D d U b ∧
      ¬Fluct.ClearColors a (p.atSlot U (fun _ => 0)) (p.atSlot U (fun _ => 1))
        (p.atSlot U (fun _ => 2)) b) ≤ 11*a := by
  have t := p.clean supp norm r core within (fun _ => 0) (fun _ => 1) (fun _ => 2)
    (fun j => by rw [h.x,h.y,h.z]; exact (d j).independent)
  simpa only [h.x,h.y,h.z,onFace] using t

#print axioms Parent.clean
end ConcreteF.Windows.Observe.Horizontal
