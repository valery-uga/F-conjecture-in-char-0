import ObservePaint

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

def volume (T : Table Ground) (J : Type) (U : Finset (Posn Ground)) (b : Rows T J U) :=
  T.W U b.2

omit [Fintype J] in
theorem volume_nn (T : Table Ground) (J : Type) (U : Finset (Posn Ground)) (b : Rows T J U) :
    0 ≤ volume T J U b := T.W_nn _ _

theorem transfer (h : Named D star) (q : Partner D F star)
    (p : Profiles D s i e) (l : Profiles F s i e)
    (supp : supported D U) (norm : ∑ j, sqNorm T (D j).f ≤ 1)
    (r : Rates s i e a L m n M H K) (la : L ≤ a) (one : a ≤ 1)
    (core : Core T) (within : U ⊆ T.expand omegaK actionDepth)
    (u : J → RatFunc Ground) (fit : ∀ j, u j ∈ (F j).tests s i)
    (π : Paint) (G : Rows T J U → Prop) {τ : ℝ} (ht : 0 < τ)
    (high : ∀ b, G b → τ ≤ (D b.1).f (row T U b.2))
    (inc : ∀ b, G b → π.val (localColor D U b X) = 1 ∧
      π.val (localColor D U b 0) = 2 ∧ π.val (localColor D U b (endpoint star)) = 3) :
    mass (volume T J U) (fun b => G b ∧ π.val (localColor D U b (X+u b.1)) ≠ 1) ≤
      36*Real.sqrt a/τ^2 := by
  have hp : Named (fun j => (D j).painted π) star := ⟨h.lin,h.first,h.second,h.third⟩
  have qp : Partner (fun j => (D j).painted π) (fun j => (F j).painted π) star :=
    ⟨q.lin,q.kind,q.first,q.g,q.f⟩
  have test := displacement hp qp (p.painted π) (l.painted π) (U:=U) supp norm
    r la one (painted_core core π) within u fit
  exact Fluct.undo_child (volume_nn T J U)
    (H:=eventAt (fun j => (D j).painted π) U star) (fun b hb => inc b hb)
    ht high test

#print axioms transfer
end ConcreteF.Windows.Observe.Horizontal
