import ObserveMaximum
open scoped Classical NumberField
open NumberField RationalSections RationalSections.Localization RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.Physical ConcreteF.TriEnergy ConcreteF.Motions
open ConcreteF.SecondChart ConcreteF.CRT
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.TriEnergy.Positive (Family conflict pad_in)
open ConcreteF.TriEnergy.Signed (atCore)
open ConcreteF.LinearChild (loss pos top)
open ExplicitCurve (H E P Size)
noncomputable section
namespace ConcreteF.Windows.Colors
set_option maxHeartbeats 1000000
set_option maxRecDepth 4700
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
open Regular
open ConcreteF.LinearChild (Menu number)
variable {T : Table Ground} {p r j i k : ℕ} {V : Type} [Fintype V]
    {π : V → PrimeOf Ground} {A : V → T.Active → Prop}
open ConcreteF.Windows.Observe ConcreteF.Windows.Observe.Horizontal

def face (m : Menu p) (g : LinearChild.good m) : Face :=
  ⟨m.1.val,m.2.1.val,m.2.2.val,g⟩

def mark (m : Menu p) : Fin 3 → Pt Ground := ![m.1.val,m.2.1.val,m.2.2.val]

theorem mark_mem (m : Menu p) (l : Fin 3) : mark m l ∈ points p := by
  fin_cases l
  · exact m.1.property
  · exact m.2.1.property
  exact m.2.2.property

theorem mark_sec (m : Menu p) (g : LinearChild.good m) (l : Fin 3) :
    sec (mark m l) = original (face m g) l := by fin_cases l <;> rfl

theorem mark_of_vertex (m : Menu p) {x : Pt Ground} (h : vertex m x) :
    ∃ k, x = mark m k := by
  rcases h with e|e|e
  · exact ⟨0,e⟩
  · exact ⟨1,e⟩
  exact ⟨2,e⟩

structure Covered (T : Table Ground) (p time test : ℕ)
    {V : Type} [Fintype V] (π : V → PrimeOf Ground) (A : V → T.Active → Prop)
    (m : Menu p) (g : LinearChild.good m) where
  v : V → AllPlaces Ground
  same : ∀ j i, A j i → v j = Sum.inr (π j)
  t : ℕ
  x : ℕ
  j0 : ℕ
  big : primeP ≤ t
  le : E t ≤ x
  reach : 2*Pack.reach x ≤ time
  later : test+1 ≤ jump j0 x
  room : jump 24 (jump j0 x) ≤ actionDepth
  pack : Pack T t x j0 (fun _ => face m g) v
  τ : ℝ
  pos : 0 < τ
  one : τ ≤ 1
  bound : (∑ j, mass T.wt (fun b => A j b ∧ LinearChild.active T m b ∧ ¬pack.cover τ j b)) +
    18*charge t τ ≤ loss (jump 10 p)

structure Coverage (T : Table Ground) (p r i j : ℕ) {V : Type} [Fintype V]
    (π : V → PrimeOf Ground) (A : V → T.Active → Prop) where
  time : ℕ
  low : r ≤ time
  high : time ≤ jump i r
  all : ∀ (m : Menu p) (g : LinearChild.good m),
    Nonempty (Covered T p time (jump j time) π A m g)

def PlaceEstimate (T : Table Ground) : Prop :=
  ∀ {V : Type} [Fintype V] {π : V → PrimeOf Ground} {A : V → T.Active → Prop}
    {p r k : ℕ}, ColorInput T p r k π A → ∀ i j : ℕ, j+1500 ≤ i → i+1000 ≤ k →
      Nonempty (Coverage T p r i j π A)

end ConcreteF.Windows.Colors
