import ObserveChildGrid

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

def weightAt (D : J → Chart T) (U : Finset (Posn Ground)) (b : Rows T J U) :=
  (D b.1).f (row T U b.2)

def changedAt (D : J → Chart T) (d : J → Face) (U : Finset (Posn Ground)) (u : J → Ground) :=
  color D U (fun j => sec (d j).x+C (u j)*(d j).side)

theorem Parent.single (h : Parent D d (s.B (i+1))) (p : Profiles D s i e)
    (c : Children D d s i e U)
    (supp : supported D U) (norm : ∑ j, sqNorm T (D j).f ≤ 1)
    (r : Rates s i e a L m n M H K) (la : L ≤ a) (one : a ≤ 1)
    (core : Core T) (within : U ⊆ T.expand omegaK actionDepth)
    (inc : ∀ b, G b → old D d U b) (ht : 0 < τ)
    (high : ∀ k b, G b → τ ≤ weightAt (c.full k) U b)
    (g : Grid (E (s.B (i+1))) M) (l : Fin M) :
    mass (density D U) (fun b => G b ∧ changedAt D d U (fun _ => g.value l) b ≠ 1) ≤
      17*a + 108*Real.sqrt a/τ^2 := by
  have child (k) := c.bound r la one core within G inc ht k (high k)
    (fun _ => g.value l) (fun j => c.near r.base g l j k)
  have mem (j) : sec (d j).x+C (g.value l)*(d j).side - (D j).x 0 ∈ (D j).tests s i := by
    rw [h.x,add_sub_cancel_left]
    exact h.near p r.base g j l
  have cmp (l' : Fin 4) := at_color p supp norm r 0 l' _ mem
  have main (b) (hb : G b) : onFace D d U b :=
    ⟨(inc b hb).1,(inc b hb).2.1,(inc b hb).2.2.1⟩
  exact Fluct.child_comparison (volume_nn T J U) (f:=weightAt D U)
    (fun b => h.unit b.1 _) ((density_total supp).trans_le norm) G r.pos main
    (h.clean p supp norm r core within)
    (fun b pos _ => h.active p r core within (fun _ => g.value l) (fun _ => g.depth l) b pos)
    (child 1) (child 2) (child 0) (cmp 2) (cmp 3)

#print axioms Parent.single
end ConcreteF.Windows.Observe.Horizontal
