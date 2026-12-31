import ObserveNames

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

variable {T : Table Ground} {J : Type} [Fintype J] {t x j0 : ℕ}
open RatFunc (X C)
open ConcreteF.SecondChart
open Horizontal
variable {v : J → AllPlaces Ground} {d : J → Face}

structure Pack (T : Table Ground) (t x j0 : ℕ) (d : J → Face) (v : J → AllPlaces Ground) where
  labels : ∀ j, NamedAt (d j) x
  main : System T t x j0 (fun _ => 1) false v
  side : ∀ k, System T t x j0 (fun j => (d j).coord k) (Face.star k) v

namespace Pack
variable (a : Pack T t x j0 d v)
abbrev Index := Option (Fin 3 × Bool)

def series : Index → J → Chart T
  | none => a.main.series true (fun j => original (d j))
  | some (k,false) => (a.side k).series false (fun _ => other k)
  | some (k,true) => (a.side k).series (Face.star k) (fun _ => extra k)

def rate : Index → J → ℝ
  | none => a.main.drift
  | some (k,_) => (a.side k).drift

theorem choose (big : primeP ≤ t) (le : E t ≤ x) :
    ∃ i, Nonempty (∀ k, Profiles (a.series k) (schedule j0 big le) i (error t)) ∧ i < steps t := by
  refine select (j0:=j0) big le (by decide : Fintype.card Index ≤ 10) a.series a.rate ?_ ?_ ?_ ?_
  · rintro (_|⟨k,h⟩)
    · exact a.main.nonneg
    exact (a.side k).nonneg
  · rintro (_|⟨k,h⟩)
    · exact a.main.norm _ _
    cases h <;> exact (a.side k).norm _ _
  · rintro (_|⟨k,h⟩)
    · exact a.main.budget
    exact (a.side k).budget
  rintro (_|⟨k,h⟩)
  · exact a.main.ready _ _ big le (fun j => (a.labels j).anchor)
  cases h
  · exact (a.side k).ready _ _ big le (fun _ => other_anchor k)
  exact (a.side k).ready _ _ big le (fun _ => extra_anchor k)

variable {N i : ℕ} {s : Schedule N} {e : ℝ}

def children (big : primeP ≤ t) (le : E t ≤ x) (room : jump 24 (jump j0 x) ≤ actionDepth)
    (p : ∀ k, Profiles (a.series k) s i e) :
    Children (a.series none) d s i e (T.expand omegaK actionDepth) where
  full k := a.series (some (k,false))
  sub k := a.series (some (k,true))
  named _ := ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  link k := ⟨fun _ => rfl,fun _ => rfl,fun _ => by
    change extra k 0 = X
    unfold extra
    split <;> rfl,fun _ => rfl,fun _ => rfl⟩
  pos _ _ := (one_mul _).symm
  all k := p (some (k,false))
  avg k := p (some (k,true))
  supp k := (a.side k).support _ _ big le room
  norm k := (a.side k).norm _ _

#print axioms choose
end Pack
end ConcreteF.Windows.Observe
