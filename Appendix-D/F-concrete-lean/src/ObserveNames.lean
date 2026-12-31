import ObserveJoint

/-! A bounded witness for the full quadratic group supplies both its
quadratic chart and the linear restriction used in the starred case. -/
open scoped Classical
open ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy
open ConcreteF.TriEnergy.Residual.FixedField (sites sites_mono)
open RationalSections.Localization (AllPlaces placeNorm)
open ExplicitCurve (E)
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 950000
set_option maxRecDepth 4600
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
open Counts

variable {T : Table Ground} {J : Type} [Fintype J] {t x : ℕ}
open RatFunc (X C)
open ConcreteF.SecondChart
open Horizontal
variable {p : Pt Ground}

def original (d : Face) : Fin 3 → RatFunc Ground := ![sec d.x,sec d.y,sec d.z]

def other (k : Fin 3) : Fin 3 → RatFunc Ground := ![X,0,endpoint (Face.star k)]
def extra (k : Fin 3) : Fin 3 → RatFunc Ground :=
  if Face.star k then fun _ => X else other k

theorem sec_anchor (h : Bdd omegaK x p) : Anchor true x (sec p) :=
  ⟨0,p.1,p.2,by simp [poly,sec,RationalSections.LabelHeight.lin],fun _ => rfl,by rw [map_zero]; exact opSet_zero _ _,h⟩

structure NamedAt (d : Face) (x : ℕ) : Prop where
  x0 : Bdd omegaK x d.x
  x1 : Bdd omegaK x d.y
  x2 : Bdd omegaK x d.z

theorem NamedAt.anchor {d : Face} (h : NamedAt d x) (j) : Anchor true x (original d j) := by
  fin_cases j
  · exact sec_anchor h.x0
  · exact sec_anchor h.x1
  exact sec_anchor h.x2

theorem X_anchor (b : Bool) : Anchor b x X :=
  ⟨0,1,0,by simp [poly],fun _ => rfl,by rw [map_zero]; exact opSet_zero _ _,
    by rw [map_one]; exact opSet_one _ _,by rw [map_zero]; exact opSet_zero _ _⟩

theorem other_anchor (k j : Fin 3) : Anchor false x (other k j) := by
  have z : C (0:Ground) ∈ opSet omegaK x := by rw [map_zero]; exact opSet_zero _ _
  have o : C (1:Ground) ∈ opSet omegaK x := by rw [map_one]; exact opSet_one _ _
  fin_cases j
  · exact X_anchor false
  · exact ⟨0,0,0,by simp [other,poly],by simp,z,z,z⟩
  change Anchor false x (endpoint (Face.star k))
  unfold endpoint
  split
  · exact ⟨1,0,0,by simp [poly],by simp,o,z,z⟩
  exact ⟨0,0,1,by simp [poly],by simp,z,z,o⟩

theorem extra_anchor (k j : Fin 3) : Anchor (Face.star k) x (extra k j) := by
  unfold extra
  cases h : Face.star k
  · exact other_anchor k j
  exact X_anchor true

#print axioms extra_anchor
end ConcreteF.Windows.Observe
