import ObserveLineList
/-! A uniform bound for the three interpolation coefficients at all places. -/
open scoped Classical
open ConcreteF.CRT ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy.Signed
open RationalSections RationalSections.LabelHeight
open RationalSections.Localization (AllPlaces placeNorm)
open RatFunc (C)
open ExplicitCurve (P E)
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {x : ℕ} {a b c : Ground}
variable {m d : ℕ} {A : Type} {v : AllPlaces Ground} {s : ℕ}
    {u y z : A → Ground} {linear starred : Bool}

open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.TriEnergy
variable {N : ℕ}
variable {T : Table Ground} {g : Posn Ground} {f : T.Point → ℝ} {δ : ℝ}
variable {B : ℕ} {h l : RatFunc Ground}

theorem pair_samples (big : primeP ≤ B) (hv : v ∈ sites B) (hm : m ≤ B)
    (one : Anchor linear B h) (two : Anchor linear B l) (starred : Bool) :
    ∃ dir, Nonempty (Samples linear starred v B m h h dir) ∧
      Nonempty (Samples linear starred v B m l h dir) := by
  obtain ⟨u,near,gen,bound⟩ := perturb big hv one two starred
  refine ⟨l-h+u,?_,?_⟩
  · exact list_on_line big hv hm (u:=0) 0 (by simp)
      (zero_box (by positivity)) gen bound
  exact list_on_line big hv hm (u:=u) 1 (by rw [map_one,one_mul]; ring) near gen bound

structure Three (linear starred : Bool) (v : AllPlaces Ground) (B m : ℕ)
    (x y z : RatFunc Ground) where
  base : RatFunc Ground
  dir : RatFunc Ground
  first : Samples linear starred v B m x base dir
  second : Samples linear starred v B m y base dir
  third : Samples linear starred v B m z base dir

theorem triples (big : primeP ≤ B) (hv : v ∈ sites B) (hm : m ≤ B)
    {x y z : RatFunc Ground} (hx : Anchor linear B x) (hy : Anchor linear B y)
    (hz : Anchor linear B z) (same : x = y ∨ x = z ∨ y = z) (starred : Bool) :
    Nonempty (Three linear starred v B m x y z) := by
  rcases same with rfl|rfl|rfl
  · obtain ⟨d,⟨a⟩,⟨c⟩⟩ := pair_samples big hv hm hx hz starred
    exact ⟨⟨_,d,a,a,c⟩⟩
  · obtain ⟨d,⟨a⟩,⟨b⟩⟩ := pair_samples big hv hm hx hy starred
    exact ⟨⟨_,d,a,b,a⟩⟩
  obtain ⟨d,⟨a⟩,⟨b⟩⟩ := pair_samples big hv hm hx hy starred
  exact ⟨⟨_,d,a,b,b⟩⟩

#print axioms triples
end ConcreteF.Windows.Observe
