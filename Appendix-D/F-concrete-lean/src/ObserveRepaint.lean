import ObserveFinish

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
open ConcreteF.Row (core_subset_expand)
open TriEnergy.Signed (atCore)
open RationalSections.Compactness (Paint)

def System.recolor {g : J → Posn Ground} {star : Bool}
    (a : System T t x j0 g star v) (p : Paint) : System (painted T p) t x j0 g star v where
  f := a.f
  d := a.d
  nn := a.nn
  size := a.size
  cost := a.cost
  supply j := ⟨(a.supply j).finite,(a.supply j).pos,fun y h m => (a.supply j).drift y h m⟩
  frame := a.frame
  place := a.place

def Pack.recolor (a : Pack T t x j0 d v) (p : Paint) : Pack (painted T p) t x j0 d v :=
  ⟨a.labels,a.main.recolor p,fun k => (a.side k).recolor p⟩

def Pack.cover (a : Pack T t x j0 d v) (τ : ℝ) (j : J) (b : T.Active) :=
  τ ≤ atCore T (a.main.f j) b ∧ ∀ k, τ ≤ atCore T ((a.side k).f j) b

theorem Face.colored {χ : RatFunc Ground → Fin 4} (f : Face)
    (h : Ordered χ f.x f.y f.z) : ∃ p : Paint, f.named (p.val ∘ χ) := by
  have hit (c : Fin 4) (hc : c ∈ ({1,2,3} : Finset (Fin 4))) :
      χ (sec f.x) = c ∨ χ (sec f.y) = c ∨ χ (sec f.z) = c := by
    rw [←(seen_three.mp h.2.1)] at hc
    simpa only [Finset.mem_insert,Finset.mem_singleton,eq_comm] using hc
  obtain ⟨p,a,b,c⟩ := Row.star_repaint _ _ _
    ⟨hit 1 (by simp),hit 2 (by simp),hit 3 (by simp)⟩
  exact ⟨p,a,b,c,(congrArg p.val h.2.2).trans a⟩

#print axioms Face.colored
end ConcreteF.Windows.Observe
