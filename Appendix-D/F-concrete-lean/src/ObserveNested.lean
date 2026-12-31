import ObserveBox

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
variable {J I : Type} [Fintype J] [Fintype I] {T : Table Ground} {N : ℕ} {e : ℝ}

structure Ladder (N : ℕ) where
  depth : ℕ → ℕ
  width : ℕ → ℝ
  nn : ∀ n, 0 ≤ width n
  step : ∀ n < N, depth n+1 ≤ depth (n+1)
  grow : ∀ n < N, width n + width n ≤ width (n+1)

namespace Ladder
variable (l : Ladder N)
def inner (i : ℕ) (linear : Bool) (v : AllPlaces Ground) :=
  box linear v (l.depth i) (l.width i)

def tests (i : ℕ) (linear : Bool) (v : AllPlaces Ground) :=
  box linear v (l.depth (i+1)-1) (l.width (i+1)/2)

theorem sub {i : ℕ} (hi : i < N) :
    l.inner i linear v ⊆ l.tests i linear v :=
  box_mono (by have := l.step i hi; omega) (by linarith only [l.grow i hi])

theorem add {i : ℕ} (hi : i < N) {h a : RatFunc Ground}
    (ah : h ∈ l.tests i linear v) (aa : a ∈ l.inner i linear v) :
    h+a ∈ l.inner (i+1) linear v :=
  box_mono (by have := l.step i hi; omega) (by linarith only) (box_add ah (l.sub hi aa))

theorem common (g : J → Posn Ground) (lin : J → Bool) (place : J → AllPlaces Ground)
    (f : J → I → T.Point → ℝ) (hf : ∀ j i, FiniteVec T (f j i))
    (hn : 0 < N) (size : ∑ j, familySq T (fun _ => 1) (f j) ≤ N*e^2) :
    ∃ n < N, ∃ p : ∀ j, Projection T (g j) (f j) (l.inner n (lin j) (place j)),
      ∃ r : J → ℝ, (∀ j, 0 ≤ r j) ∧ ∑ j, r j ^ 2 ≤ e^2 ∧
        ∀ j a, a ∈ l.tests n (lin j) (place j) → ∀ i,
          rootNorm T (shift T (translateAt (g j) a) ((p j).out i) - (p j).out i) ≤ 2*r j := by
  have inc (n) (h : n < N) (j : J) :
      l.inner n (lin j) (place j) ⊆ l.inner (n+1) (lin j) (place j) :=
    box_mono ((Nat.le_succ _).trans (l.step n h))
      ((le_add_of_nonneg_right (l.nn n)).trans (l.grow n h))
  obtain ⟨n,lt,p,r,nn,sum,dr⟩ := joint g f hf (fun n j => l.inner n (lin j) (place j))
    (fun n _ => zero_box (l.nn n)) inc hn size
  exact ⟨n,lt,p,r,nn,sum,fun j a ha => dr j a (fun _ b => l.add lt ha b)⟩

#print axioms common
end Ladder
end ConcreteF.Windows.Observe
