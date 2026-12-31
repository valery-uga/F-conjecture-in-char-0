import LinearHorizontal

/-!
# Reduction of a horizontal test to one oblique side

The last-side bound on the normalized chart is additional analytic
work. The other exits, doubling, construction of the regular witness
and the final sample are all included in this implication.
-/
open scoped Classical
open RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.Physical ConcreteF.Motions ConcreteF.Windows
open RatFunc (X)
noncomputable section
namespace ConcreteF.LinearChild
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

variable {T : Table Ground} {m : Posn Ground} {p x D n : ℕ} {β : ℝ}
    {F : T.Active → Prop}

theorem horizontal (core : Core T) (big : primeP ≤ p) (le : p ≤ x)
    (hm : small omegaK x m) (lin : isSection (m X-m 0))
    (sh : m X-m 0 ∈ opSet omegaK x)
    (start : jump 125 x ≤ D) (room : jump 12 (jump 7 D)+3 ≤ n) (paid : n ≤ actionDepth)
    (sub : ∀ i, F i → Cert (plane p) (T.colors i))
    (unfinished : mass T.wt (last T m p x D) ≤ loss x)
    (error : 16*loss x ≤ β) (sq : loss x ≤ β^2) (one : β ≤ 1) :
    T.HorizontalAt F β (m 0) (m 1-m 0) (m X-m 0) (opSet omegaK n) := by
  have high := big.trans le
  have reach := ((jump 125).grows _).trans (start.trans ((jump 7).grows _))
  have hi := high.trans reach
  have cap := ((jump 12).grows _).trans ((Nat.le_add_right _ 3).trans (room.trans paid))
  have good := from_last core big le hm lin sh start cap unfinished
  have lo : loss (jump 7 D) ≤ loss x := WordEst.inv_mono (Regular.p100 high) reach
  have a := pos high
  refine actual core hi (hm.mono reach) (by linarith) one ?_ (by linarith) (lo.trans sq) room paid
  refine (mass_mono T.wt_nn ?_).trans (good.trans (by linarith))
  rintro i ⟨hit,tri,bad⟩
  rw [SecondChart.seen_three] at tri
  exact ⟨⟨sub _ hit,SecondChart.seen_three.mpr tri⟩,bad⟩

#print axioms horizontal
end ConcreteF.LinearChild
