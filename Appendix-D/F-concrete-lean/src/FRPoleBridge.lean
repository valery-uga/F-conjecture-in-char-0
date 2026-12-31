import FRPoleDepthTests
import FolnerBridge

/-!
# From a supported original triangle to Comparisons.force

For a fixed ordered triple, push the event by one common group map.
In the new chart the prior certificates are known, so one applies the
horizontal witnesses at the prescribed small loss per place. The same
supported side supplies every required missing-color test.
-/

open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.Motions ConcreteF.SecondChart ConcreteF.Final.PoleData
open RationalSections.LabelHeight RationalSections.Compactness
noncomputable section
namespace ConcreteF

variable {k : Type*} [Field k] {T : Table k} {w : k} {n d : ℕ}

theorem Table.tests_at_most (h : T.tests w d) (le : n ≤ d) : T.tests w n := by
  intro g hg L hL
  have inc : g ∈ T.expand w d := by
    obtain ⟨q,hq,f,hf,rfl⟩ := Finset.mem_image₂.mp hg
    exact Finset.mem_image₂.mpr
      ⟨q,mem_pool.mpr ((mem_pool.mp hq).mono le),f,hf,rfl⟩
  exact h _ inc _ (hL.trans (opSet_mono w le))

namespace Physical
variable {V : Type*} [Fintype V] {x y z : Pt k} {h : Good x y z}
    {E pass : V → T.Active → Prop}
    {piece support : T.Active → Prop} {C B' : Finset (RatFunc k)}

def perPlace (V : Type*) [Fintype V] := allowance / ((Fintype.card V : ℝ)+1)
theorem perPlace_pos : 0 < perPlace V := div_pos allowance_pos (by positivity)
theorem perPlace_le : perPlace V ≤ 1 := by
  unfold perPlace allowance
  rw [div_le_iff₀ (by positivity)]
  linarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card V)]

/-- This is a test of actual parent labels. Only the pullback of the
finite comparison set is required. -/
def parentConfined (T : Table k) (_h : Good x y z)
    (piece support : T.Active → Prop) (S : Finset (RatFunc k)) : Prop :=
  ∀ i, piece i → support i → ∀ R ∈ S, isSection R →
    (T.colors i R = T.colors i (sec y) ∨ T.colors i R = T.colors i (sec z)) →
      runs (sec y) (sec z - sec y) R

omit [Fintype V] in
theorem missing_of_parent {S L : Finset (RatFunc k)} (ready : Ready w d h)
    (branch : Branch T w d h C B' piece support)
    (conf : parentConfined T h piece support S) (send : ∀ r ∈ L, gT h r ∈ S)
    {i : T.Active} (pi : piece i) (si : support i) :
    MissingOn (pole x y z) L (T.colors (T.back (gT h) i)) := by
  rw [inverse_colors ready.total (branch.safe i pi)]
  intro r hr hp hv
  exact avoids_of_confined h (T.colors i) S (conf i pi si) r (send _ hr) hp hv

theorem force_from_missing (L : V → Finset (RatFunc k))
    (missing : ∀ i, piece i → support i → ∀ v,
      MissingOn (pole x y z) (L v) (T.colors (T.back (gT h) i)))
    (cost : ∀ v, mass T.wt (fun i => E v i ∧ MissingOn (pole x y z) (L v) (T.colors i)
      ∧ ¬pass v i) ≤ perPlace V) :
    mass T.wt (fun i => piece i ∧ support i ∧
      ∃ v, E v (T.back (gT h) i) ∧ ¬pass v (T.back (gT h) i)) ≤ allowance := by
  let bad (v : V) i := E v i ∧ MissingOn (pole x y z) (L v) (T.colors i) ∧ ¬pass v i
  have all : mass T.wt (fun i => ∃ v, bad v i) ≤ allowance := by
    refine (mass_exists_le T.wt T.wt_nn bad).trans ?_
    refine le_trans (Finset.sum_le_sum fun v _ => cost v) ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, perPlace, ← mul_div_assoc,
      div_le_iff₀ (by positivity)]
    linarith [allowance_pos]
  rw [← T.back_mass (gT h)] at all
  refine le_trans (mass_mono T.wt_nn ?_) all
  rintro i ⟨pi,si,v,ev,no⟩
  exact ⟨v,ev,missing i pi si v,no⟩

variable {A J : Type*} [CommRing A] [Fintype A] [Fintype J]
    {R : V → Type*} [∀ v, CommRing (R v)] [∀ v, Fintype (R v)]

/-- This concrete input to the horizontal argument describes the
arithmetic labels to be tested. All parameters except the group witness
are functions of the earlier arithmetic data. -/
def PoleTrials (T : Table k) (w : k) (n : V → ℕ)
    (P : ∀ v, PoleData (R v) k (Arguments J A))
    (u : A → k) (c : J → k) (ξ : V → k) (t : J)
    (E : V → T.Active → Prop) : Prop :=
  ∀ v (q : Check (R v) A J),
    let D := (P v).pair u c (ξ v) t q
    T.HorizontalAt (E v) (perPlace V/(8*((Fintype.card (Check (R v) A J) : ℝ)+1)))
      (RatFunc.C (D.center q.2.2.2)) (D.u q.2.2.2) (D.w q.2.2.2) (opSet w (n v))

theorem force_of_trials (tests : T.tests w d)
    (ready : Ready w d h) (branch : Branch T w d h C B' piece support)
    (n : V → ℕ) (le : ∀ v, n v ≤ d)
    (P : ∀ v, PoleData (R v) k (Arguments J A))
    (π : ∀ v, A →+* R v) (u : A → k) (c : J → k) (ξ : V → k) (t : J)
    (same : c t = pole x y z) (ne : ∀ z, c t - endpoint k z ≠ 0)
    (reg : ∀ v, (P v).regularOffset u c (ξ v))
    (list : ∀ v q, ((P v).pair u c (ξ v) t q).Listed (opSet w (n v)))
    {S : Finset (RatFunc k)} (conf : parentConfined T h piece support S)
    (sent : ∀ v r, r ∈ opSet w (n v) → gT h r ∈ S)
    (inputs : PoleTrials T w n P u c ξ t E) :
    mass T.wt (fun i => piece i ∧ support i ∧ ∃ v, E v (T.back (gT h) i) ∧
      ¬T.candidate (P v) (π v) u c (ξ v) (T.back (gT h) i) t) ≤ allowance := by
  refine force_from_missing (pass := fun v i => T.candidate (P v) (π v) u c (ξ v) i t)
    (E := E) (h := h) (fun v => opSet w (n v)) ?_ ?_
  · exact fun _ pi si v => missing_of_parent ready branch conf (sent v) pi si
  intro v
  rw [← same]
  exact T.force_at_loss (P v) (π v) u c (ξ v) t (Table.tests_at_most tests (le v))
    ne (reg v) (list v) (E v) perPlace_pos perPlace_le (inputs v)

#print axioms missing_of_parent
#print axioms force_from_missing
#print axioms force_of_trials
end Physical
end ConcreteF
