import FolnerBridgeMoves
import NetBound

/-!
# Constructing the transports from geometric alternatives and color tests

Only the normalized events E_v need a common outgoing-slice restriction.
If the intermediate position is matched to an E_v by b, composition
a b = g puts its image under a in the core automatically. In particular
no bound on the mass of the union of all intermediate certificates is
needed in the boundary argument.
-/

open Finset
open scoped Classical
open RationalSections RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.Motions ConcreteF.SecondChart
noncomputable section
namespace ConcreteF.Physical

variable {k V J : Type*} [Field k] [Fintype V] [Fintype J]
  {T : Table k} {w : k} {d n : ℕ}
  {x y z : Pt k}
  {C B B' P : Finset (RatFunc k)} {h : Good x y z}
  {E A M pass : V → T.Active → Prop} {s : Stages T.wt E J}
  {D : J → RatFunc k ≃ₐ[k] RatFunc k}
  {piece support : T.Active → Prop}

structure Protected (T : Table k) (w : k) (d : ℕ) (E : V → T.Active → Prop) : Prop where
  safe : ∀ v i, E v i → i.1.val ∈ T.safeOut w d
  anchor : ∀ v i, E v i → seen {0,1,RatFunc.X} (T.colors i)

structure Staged (T : Table k) {E : V → T.Active → Prop} (s : Stages T.wt E J)
    (C B B' : Finset (RatFunc k)) (D : J → RatFunc k ≃ₐ[k] RatFunc k) : Prop where
  child : ∀ i, horizontal C (T.colors i) → s.later i
  old : ∀ i, s.old i → Cert B (T.colors i)
  new : ∀ i, Cert B' (T.colors i) → s.new i
  ref : ∀ j i, seen (refSet (D j)) (T.colors i) → s.ref j i

/-- The lists C and B' contain the certificates supplied by the branches.
The regular alternative uses a finite collection L in the original plane.
The support alternative must pass the prescribed pole tests up to one loss. -/
structure Branch (T : Table k) (w : k) (d : ℕ)
    (h : Good x y z) (C B' : Finset (RatFunc k)) (piece support : T.Active → Prop) : Prop where
  safe : ∀ i, piece i → i.1.val ∈ T.safeIn w d
  ordered : ∀ i, piece i → Ordered (T.colors i) x y z
  child : ∀ i, piece i → Cert C (T.colors i ∘ gT h)
  regular : ∀ i, piece i → ¬support i →
    ∃ L, Cert L (T.colors i) ∧ ∀ p ∈ L, (aT h)⁻¹ p ∈ B'

/-- Comparisons of the place and the errors from forcing the tests.
The middle color certificates can be restricted by the old event in the
proof below. The earlier and final tag functions need not be invariant. -/
structure Comparisons (T : Table k) (h : Good x y z) (B P : Finset (RatFunc k))
    (piece support : T.Active → Prop) (E M A pass : V → T.Active → Prop) : Prop where
  force : mass T.wt (fun i => piece i ∧ support i ∧
    ∃ v, E v (T.back (gT h) i) ∧ ¬pass v (T.back (gT h) i)) ≤ allowance
  first : mass T.wt (fun i => Cert B (T.colors i) ∧
    ∃ v, E v (T.back (bt h) i) ∧ ¬M v i) ≤ 6*allowance
  second : mass T.wt (fun i => Cert P (T.colors i) ∧
    ∃ v, E v (T.back (gT h) i) ∧ ¬A v i) ≤ 6*allowance

/-- Actual color comparisons used by the construction. Each place gets
one base map and one plane map. The reference indices can repeat. -/
structure TransferData (T : Table k) (w : k) (h : Good x y z)
    (B P : Finset (RatFunc k)) (E M : V → T.Active → Prop)
    (D : J → RatFunc k ≃ₐ[k] RatFunc k) where
  baseIndex : V → J
  baseColor : (∑ v, mass T.wt (fun i => E v i ∧
    T.colors i ((dT h).symm (D (baseIndex v) RatFunc.X)) ≠ T.colors i RatFunc.X)) ≤ allowance
  depth : ℕ
  plane : V → Posn k
  bound : ∀ v, small w depth (plane v)
  goes : ∀ v p, p ∈ B → plane v p ∈ P
  planeColor : (∑ v, mass T.wt (fun i => M v i ∧ Cert B (T.colors i) ∧
    ∃ j, T.colors i ((aT h)⁻¹ (plane v (chooseRep B (T.colors i) j))) ≠
      T.colors i (chooseRep B (T.colors i) j))) ≤ allowance

def matched (T : Table k) (h : Good x y z) (B : Finset (RatFunc k))
    (E M : V → T.Active → Prop) (v : V) (i : T.Active) :=
  M v i ∧ Cert B (T.colors i) ∧ E v (T.back (bt h) i)

theorem first_net (r : Ready w d h) (tags : Protected T w d E)
    (st : Staged T s C B B' D) (data : TransferData T w h B P E M D) :
    (∑ v, mass T.wt (fun i => E v i ∧ ¬s.ref (data.baseIndex v) (T.shuffle (bt h) i))) ≤
      allowance := by
  refine le_trans (sum_le_sum fun v _ => mass_mono T.wt_nn ?_) data.baseColor
  rintro i ⟨ev,no⟩
  exact ⟨ev,fun eq => no (st.ref _ _ <|
    r.base_color (tags.safe v i ev) (tags.anchor v i ev) eq)⟩

omit [Fintype J] in
theorem second_net (r : Ready w d h) (tags : Protected T w d E)
    (data : TransferData T w h B P E M D) :
    mass T.wt (fun i => (∃ v, matched T h B E M v i) ∧
      ¬Cert P (T.colors (T.shuffle (aT h) i))) ≤ allowance := by
  let err := fun v i => M v i ∧ Cert B (T.colors i) ∧
    ∃ j, T.colors i ((aT h)⁻¹ (data.plane v (chooseRep B (T.colors i) j))) ≠
      T.colors i (chooseRep B (T.colors i) j)
  refine le_trans (mass_mono T.wt_nn ?_) ((mass_exists_le _ T.wt_nn err).trans data.planeColor)
  rintro i ⟨⟨v,hm,old,ev⟩,no⟩
  refine ⟨v,hm,old,?_⟩
  apply Classical.byContradiction
  intro miss
  apply no
  exact r.plane_color (tags.safe v _ ev) old (data.bound v) (data.goes v)
    (fun j => Classical.byContradiction fun hne => miss ⟨j,hne⟩)

/-- This is a constructor of the actual finite permutation diagram.
The remaining estimates are on specified color observations, tag
comparisons and branch events. -/
def transports (r : Ready w d h) (tags : Protected T w d E)
    (st : Staged T s C B B' D) (branch : Branch T w d h C B' piece support)
    (cmp : Comparisons T h B P piece support E M A pass)
    (data : TransferData T w h B P E M D) :
    Transports s A pass piece where
  c := T.back (gT h)
  m := T.back (aT h)
  b := T.shuffle (bt h)
  child_wt := T.back_wt _
  middle_wt := T.back_wt _
  factor i hi := r.factor (branch.safe i hi)
  in_child i hi := st.child _ <|
    r.child (branch.safe i hi) (branch.ordered i hi) (branch.child i hi)
  supported := support
  in_middle i hi notsup := by
    obtain ⟨_,reg,inc⟩ := branch.regular i hi notsup
    exact st.new _ <| r.middle_cert (branch.safe i hi) reg inc
  pole_loss := cmp.force
  net := data.baseIndex
  first := first_net r tags st data
  middle := matched T h B E M
  compare₁ := by
    refine le_trans (mass_mono T.wt_nn ?_) cmp.first
    rintro i ⟨old,v,ev,miss⟩
    exact ⟨st.old i old,v,ev,fun mv => miss ⟨mv,st.old i old,ev⟩⟩
  parent := fun i => Cert P (T.colors i)
  second := second_net r tags data
  compare₂ := cmp.second

#print axioms first_net
#print axioms second_net
#print axioms transports
end ConcreteF.Physical
