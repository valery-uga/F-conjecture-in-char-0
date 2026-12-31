import CRTLatticeProduct

/-!
# A finite tree of offers with a schedule at each internal node

The induction keeps every state above the initial window, charges every
node to the global depth and embeds its complete output into that of
the root. No vector, table or probability chosen by minimization is used
by the recursion. The additional tests are supplied by the node rule
only after the zero child and all list children have returned.
-/
open scoped Classical NumberField
open NumberField RationalSections ExplicitCurve
open ConcreteF.CRT ConcreteF.CRT.Lattice
open ConcreteF.TriEnergy.Tree
noncomputable section
namespace ConcreteF.TriEnergy.Residual.FixedField
set_option exponentiation.threshold 2048
set_option maxRecDepth 5000
set_option maxHeartbeats 1900000
attribute [local irreducible] ConcreteF.dimD ConcreteF.primeP

variable {t : ℝ} {x y d e A D h : ℕ} {K : ℕ → Size} {P : ℕ → Branch t → Prop}

structure Finished (P : ℕ → Branch t → Prop) (A x d : ℕ) {n : ℕ} (p : Bundle t n)
    : Prop extends Correct P A x d p where
  enclosed : ∀ i, (p.offers i).output ⊆ p.result.set

def leaf (t : ℝ) : Bundle t 0 :=
  ⟨⟨{1},Finset.mem_singleton_self _⟩,fun i => PEmpty.elim i,fun i => PEmpty.elim i⟩

theorem leaf_finished (P : ℕ → Branch t → Prop) (A x d : ℕ) :
    Finished P A x d (leaf t) :=
  ⟨⟨(leaf t).result.one,Allowed.one x d,fun i => PEmpty.elim i,fun i => PEmpty.elim i⟩,
   fun i => PEmpty.elim i⟩

def attach (x : ℕ) (T : Bundle t h) (b : Calls t → Bundle t h) (Z : Finset Groundˣ) :
    Bundle t (h+1) :=
  let top := branch T.result (fun i => (b i).result) Z
  { result := ⟨top.output,top.output_one⟩
    offers := fun i => match (show Option (Option (Calls t) × Node (Calls t) h) from i) with
      | none => top
      | some (none,r) => T.offers r
      | some (some j,r) => (b j).offers r
    states := fun i => match (show Option (Option (Calls t) × Node (Calls t) h) from i) with
      | none => x
      | some (none,r) => T.states r
      | some (some j,r) => (b j).states r }

theorem attach_finished {T : Bundle t h} {b : Calls t → Bundle t h} {Z : Finset Groundˣ}
    {u v : Calls t → ℕ}
    (start : A ≤ x) (center : Finished P A y d T)
    (child : ∀ i, Finished P A (u i) (v i) (b i))
    (done : Legal x e (branch T.result (fun i => (b i).result) Z).output)
    (spec : P x (branch T.result (fun i => (b i).result) Z)) :
    Finished P A x e (attach x T b Z) := by
  let q := attach x T b Z
  let B := branch T.result (fun i => (b i).result) Z
  refine ⟨⟨?_,done,?_,?_⟩,?_⟩
  · rw [Reaches]
    refine ⟨(show Node (Calls t) (h+1) from none),rfl,?_,?_⟩
    · exact Reaches.map (fun i => some (none,i)) (fun _ => rfl) center.tree
    intro j
    exact Reaches.map (fun i => some (some j,i)) (fun _ => rfl) (child j).tree
  · change ∀ i : Option (Option (Calls t) × Node (Calls t) h), A ≤ q.states i
    rintro (_|⟨(_|j),i⟩)
    · exact start
    · exact center.state i
    exact (child j).state i
  · change ∀ i : Option (Option (Calls t) × Node (Calls t) h), P (q.states i) (q.offers i)
    rintro (_|⟨(_|j),i⟩)
    · exact spec
    · exact center.spec i
    exact (child j).spec i
  change ∀ i : Option (Option (Calls t) × Node (Calls t) h), (q.offers i).output ⊆ B.output
  rintro (_|⟨(_|j),i⟩)
  · exact Finset.Subset.refl _
  · exact (center.enclosed i).trans (B.center_test.trans B.test_mem)
  exact ((child j).enclosed i).trans (B.child_mem j)

namespace Rule
variable (rule : Rule t D A K P)
include rule

theorem partial_tree (h : ℕ) (level : h ≤ D) (x : ℕ)
    (start : A ≤ x) (stop : K h x ≤ K D A) :
    ∃ p : Bundle t h, Finished P A x (K h x) p := by
  induction h generalizing x with
  | zero => exact ⟨leaf t,leaf_finished P A x _⟩
  | succ h ih =>
    have depth := Nat.le_of_succ_le level
    have big := rule.big.trans start
    have tol := rule.tol.trans (Nat.cast_le.mpr start)
    have grow := start.trans (E.grows x)
    obtain ⟨T,center⟩ := ih depth (E x) grow ((rule.center h level x start).trans stop)
    obtain ⟨y,pre,paid,next⟩ := rule.step h level x start stop T.result center.result
    have ay := grow.trans pre
    have py := rule.big.trans ay
    have ty := rule.tol.trans (Nat.cast_le.mpr ay)
    let u (j : Calls t) := requestAt (K h) y (callCount t) j.1.val j.2.val
    have local_size (j : Calls t) : y ≤ u j := request_initial _ _ _ _ _
    have smaller (j : Calls t) : K h (E (u j)) ≤ K D A :=
      (Nat.le_succ _).trans ((room_product (K h) py ty j.1 j.2).trans (paid.trans stop))
    have children (j : Calls t) := ih depth (E (u j))
      (ay.trans ((local_size j).trans (E.grows _))) (smaller j)
    choose b child using children
    let a := fun j => (b j).result
    have req (r i : Slot t) : ListReply (K h) (requestAt (K h) y (callCount t) r.val i.val)
        (a (r,i)).set :=
      (child (r,i)).result.reply (py.trans (local_size (r,i)))
    obtain ⟨Z,tests,spec⟩ := next a req
    have done := branch_done (T := T.result) (b := a) big tol pre paid center.result req tests
    exact ⟨attach x T b Z,attach_finished (u := fun j => E (u j))
      (v := fun j => K h (E (u j))) start center child done spec⟩

theorem tree_with_subset : ∃ p : Bundle t D, Finished P A A (K D A) p :=
  rule.partial_tree D le_rfl A le_rfl le_rfl

theorem tree : ∃ p : Bundle t D, Correct P A A (K D A) p := by
  obtain ⟨p,hp⟩ := rule.tree_with_subset
  exact ⟨p,hp.toCorrect⟩
end Rule

theorem tree_at_level (K : Size) (pos : 0 < t)
    (rule : Rule t (levels t) A (treeCost K) P) :
    ∃ p : Bundle t (levels t), Finished P A A (H 1 K A) p := by
  obtain ⟨p,u⟩ := rule.tree_with_subset
  exact ⟨p,⟨⟨u.tree,u.result.mono le_rfl (treeCost_paid K rule.big rule.tol pos) le_rfl,
    u.state,u.spec⟩,u.enclosed⟩⟩

#print axioms Rule.tree_with_subset
#print axioms Rule.tree
#print axioms tree_at_level
end ConcreteF.TriEnergy.Residual.FixedField
