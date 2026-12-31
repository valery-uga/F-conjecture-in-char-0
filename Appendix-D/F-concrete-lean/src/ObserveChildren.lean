import ObserveVertexMap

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
open ConcreteF.SecondChart (sec fourth)

structure Children (D : J → Chart T) (d : J → Face) (s : Schedule N) (i : ℕ)
    (e : ℝ) (U : Finset (Posn Ground)) where
  full : Fin 3 → J → Chart T
  sub : Fin 3 → J → Chart T
  named : ∀ k, Named (full k) (Face.star k)
  link : ∀ k, Partner (full k) (sub k) (Face.star k)
  pos : ∀ k j, (full k j).g = (D j).g * (d j).coord k
  all : ∀ k, Profiles (full k) s i e
  avg : ∀ k, Profiles (sub k) s i e
  supp : ∀ k, supported (full k) U
  norm : ∀ k, ∑ j, sqNorm T (full k j).f ≤ 1

variable {d : J → Face}

def old (D : J → Chart T) (d : J → Face) (U : Finset (Posn Ground)) (b : Rows T J U) :=
  (d b.1).named (localColor D U b)

def success (D : J → Chart T) (d : J → Face) (U : Finset (Posn Ground)) (k : Fin 3)
    (u : J → Ground) (b : Rows T J U) :=
  localColor D U b ((d b.1).vertex k + C (u b.1)*(d b.1).side) = k.succ

theorem Children.bound (c : Children D d s i e U)
    (r : Rates s i e a L m n M H K) (la : L ≤ a) (one : a ≤ 1)
    (core : Core T) (within : U ⊆ T.expand omegaK actionDepth)
    (G : Rows T J U → Prop) (inc : ∀ b, G b → old D d U b)
    {τ : ℝ} (ht : 0 < τ) (k : Fin 3)
    (high : ∀ b, G b → τ ≤ (c.full k b.1).f (row T U b.2))
    (u : J → Ground) (fit : ∀ j, Face.change (u j) k ∈ (c.sub k j).tests s i) :
    mass (volume T J U) (fun b => G b ∧ ¬success D d U k u b) ≤ 36*Real.sqrt a/τ^2 := by
  have eq (b : Rows T J U) (x : RatFunc Ground) :
      localColor (c.full k) U b x = localColor D U b ((d b.1).coord k x) := by
    simp only [localColor,c.pos,Equiv.Perm.mul_apply]
  have l := transfer (c.named k) (c.link k) (c.all k) (c.avg k) (c.supp k) (c.norm k)
    r la one core within (fun j => Face.change (u j) k) fit (Face.rename k) G ht high
    (fun b h => by simp only [eq]; exact (d b.1).active (inc b h) k)
  refine (mass_mono (volume_nn _ _ _) ?_).trans l
  rintro b ⟨h,no⟩
  refine ⟨h,?_⟩
  rw [eq]
  exact fun z => no ((d b.1).changed _ _ _ z)

#print axioms Children.bound
end ConcreteF.Windows.Observe.Horizontal
