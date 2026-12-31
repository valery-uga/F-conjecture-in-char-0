import LinearWindow

/-!
# A simultaneous additive test in finitely many charts

Include the identity to retain the original direction. The depth K
may depend on the final window. At each step the continuation pays
for all remaining choices, so earlier vectors can be restricted to it.
-/
open scoped Classical
open ExplicitCurve (H Size repeatFn count)
open ConcreteF.Motions ConcreteF.Windows
noncomputable section
namespace ConcreteF.LinearChild
set_option maxHeartbeats 950000
set_option maxRecDepth 4300
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

def planFor (K : Size) (n : ℕ) := repeatFn (H 8).run n K

variable {T : Table Ground} {I : Type} {u b : ℕ} {α η : ℝ}

theorem list (core : Core T) (big : primeP ≤ u)
    (m : I → Posn Ground) (hm : ∀ i, small omegaK u (m i)) (K : Size)
    (la : loss u ≤ α) (ha : α ≤ 1) (he : η ≤ 1)
    (l : List I) (le : u ≤ b) (el : loss b ≤ η) (room : planFor K l.length b ≤ actionDepth) :
    ∃ r, b ≤ r ∧ K r ≤ planFor K l.length b ∧
      ∀ i ∈ l, Window T u (m i) r (K r) α η := by
  induction l generalizing b with
  | nil => exact ⟨b,le_rfl,le_rfl,by simp⟩
  | cons i l ih =>
    obtain ⟨c,bc,paid,h⟩ := window core big le (hm i) (planFor K l.length) la ha el he room
    have later := (WordEst.inv_mono (Regular.p100 (big.trans le)) bc).trans el
    obtain ⟨r,cr,kr,all⟩ := ih (le.trans bc) later (paid.trans room)
    refine ⟨r,bc.trans cr,kr.trans paid,?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|mem
    · exact h.later (big.trans (le.trans bc)) cr kr
    exact all j mem

theorem synchronized [Fintype I] (core : Core T) (big : primeP ≤ u)
    (m : I → Posn Ground) (hm : ∀ i, small omegaK u (m i)) (K : Size)
    (la : loss u ≤ α) (ha : α ≤ 1) (he : η ≤ 1) (le : u ≤ b) (el : loss b ≤ η)
    (card : Fintype.card I ≤ count b) (room : H 9 K b ≤ actionDepth) :
    ∃ r, b ≤ r ∧ K r ≤ H 9 K b ∧ ∀ i, Window T u (m i) r (K r) α η := by
  let l := (Finset.univ : Finset I).toList
  have many : l.length ≤ count b := by simpa [l] using card
  have fit : planFor K l.length b ≤ H 9 K b :=
    ExplicitCurve.repeat_level (H 8) (ExplicitCurve.srefl K) many b
  obtain ⟨r,br,kr,w⟩ := list core big m hm K la ha he l le el (fit.trans room)
  exact ⟨r,br,kr.trans fit,fun i => w _ (by simp [l])⟩

#print axioms synchronized
end ConcreteF.LinearChild
