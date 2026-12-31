import ResidualSignedCost

/-!
# The offer tree with all signed horizontal experiments

Every node supplies its own finite place set and tests for the signed
decomposition. Both laws for each amplitude stage are prepared using
the same tree of scalar lists. The caller's cuts may be prescribed
after the center and the finite place set have been observed.
-/
open scoped Classical NumberField
open NumberField ExplicitCurve
open ConcreteF.CRT ConcreteF.CRT.Lattice
open ConcreteF.Final ConcreteF.TriEnergy.Tree ConcreteF.TriEnergy.Signed
open ConcreteF.TriEnergy.Spectral
noncomputable section
namespace ConcreteF.TriEnergy.Residual.FixedField
set_option exponentiation.threshold 2048
set_option maxRecDepth 5500
set_option maxHeartbeats 1300000
attribute [local irreducible] ConcreteF.dimD ConcreteF.primeP

variable {t : ℝ} {K : Size} {x d e u A : ℕ} {o : Branch t} {ht : 0 < t}

structure PreparedNode (x d u : ℕ) (o : Branch t) (ht : 0 < t) : Prop where
  place : PlaceInput (sites x) d (precision x)
  tests : testsAt o (sites x)
    (requestDepth (horizontalPlan x d ht) (Gen d) (precision x) d u) (precision x:ℝ)⁻¹
  samples : ∀ T, SingleExperiments (horizontalPlan x d ht) T o
    (basisGen (sites x) d) (radiusGen place.two place.cap) (precision x) u

theorem PreparedNode.respond (h : PreparedNode x d u o ht)
    {Y : Cut ↥(sites x) → Finset Groundˣ} (hy : Eligible (sites x) d (precision x) Y) :
    ∃ φ : ↥(sites x) → Groundˣ → Groundˣ,
      (∀ v, liftNeeded Y φ v ⊆ Tree.generators (liftedGen φ (basisGen (sites x) d)) v) ∧
      requested Y φ ⊆ o.tests ∧
      ∀ T : Table Ground, (horizontalPlan x d ht).Prepared
        (liftedGen φ (basisGen (sites x) d)) (signGen h.place.two)
        (radiusGen h.place.two h.place.cap) T o omegaK u := by
  obtain ⟨φ,_,need,finish⟩ := choose_generators (J := Calls t) h.place ht hy u
  obtain ⟨ask,ok⟩ := finish o h.tests
  exact ⟨φ,need,ask,fun T => ok T (h.samples T)⟩

structure SignedReady (K : Size) (e : ℕ) {t : ℝ} (ht : 0 < t)
    (x : ℕ) (o : Branch t) : Prop where
  rows : RowReady K {(1,0)} e x o
  node : ∃ b u, E x ≤ b ∧ b ≤ e ∧ Legal (E x) b o.center ∧
    extra x (K b) ⊆ o.tests ∧ u ≤ e ∧ PreparedNode x (K b) u o ht

theorem signed_rule (K : Size) (big : primeP ≤ A)
    (pos : 0 < t) (small : t ≤ 1) (tol : t⁻¹ ≤ A) (lim : H 1 K A ≤ e) :
    Rule t (levels t) A (treeCost K) (SignedReady K e pos) := by
  refine ⟨big,tol,fun h _ _ ax => treeCost_center K h (big.trans ax),?_⟩
  intro h _ x ax step T center
  let F := treeCost K h
  let b := F (E x)
  let d := K b
  let y := signedSize d
  let u := H 0 F y
  have xb : E x ≤ b := F.grows _
  have bd : b ≤ d := K.grows _
  have dy : d ≤ y := signed_grows _
  have yu : y ≤ u := (H 0 F).grows _
  have xy := xb.trans (bd.trans dy)
  have ay := ax.trans ((E.grows _).trans xy)
  have ample : E u+1 ≤ treeCost K (h+1) x := signed_room K h (big.trans ax)
  have paid : u ≤ treeCost K (h+1) x := (E.grows u).trans ((Nat.le_succ _).trans ample)
  have final := step.trans ((treeCost_paid K big tol pos).trans lim)
  have be : b ≤ e := (treeCost_center K h (big.trans ax)).trans final
  have ready : Paid x d pos :=
    FixedField.paid (big.trans ax) pos (tol.trans (Nat.cast_le.mpr ax)) (xb.trans bd)
  refine ⟨y,xy,paid,?_⟩
  intro reply req
  let Z := extra x (E u)
  have ext : Extra x (treeCost K (h+1) x - 1) Z :=
    (extra_allowed _ _).mono le_rfl (Nat.le_sub_one_of_lt ample) le_rfl
  let o := branch T reply Z
  have ask : extra x (K b) ⊆ o.tests :=
    (extra_mono (dy.trans (yu.trans (E.grows u)))).trans (branch_extra T reply Z)
  have high := big.trans ay
  have bt := tol.trans (Nat.cast_le.mpr ay)
  let s := branchSchedule F high pos small bt T reply req Z
  let _ := slot_nonempty pos
  have depth : supportDepth (E (standardEnd F y t)) ≤ u := standard_price F high bt
  have ue := paid.trans final
  refine ⟨Z,ext,⟨⟨⟨b,xb,be,center,ask⟩,?_⟩,
    ⟨b,u,xb,be,center,ask,ue,ready.place,?_,?_⟩⟩⟩
  · intro Y _ table w hw m c l z hp ε hε
    exact s.rows (pairCoefficients ready.scalar) (depth.trans ue) table w hw m c l z hp hε
  · exact (contains_tests (branch_extra T reply Z)).mono (ready.tests _ yu)
  intro table
  have n0 := (by decide : 0 < 100).trans_le ready.place.fine
  exact s.singleExperiments (horizontalPlan x d pos) (basisGen (sites x) d)
    (radiusGen ready.place.two ready.place.cap) ready.scalar ready.place.start
    (fun v a => basisGen_small v a) n0 ready.slots ready.words depth table

theorem signed_tree (K : Size) (big : primeP ≤ A) (pos : 0 < t)
    (small : t ≤ 1) (tol : t⁻¹ ≤ A) :
    ∃ p : Bundle t (levels t),
      Finished (SignedReady K (H 1 K A) pos) A A (H 1 K A) p :=
  tree_at_level K pos (signed_rule K big pos small tol le_rfl)

#print axioms PreparedNode.respond
#print axioms signed_rule
#print axioms signed_tree
end ConcreteF.TriEnergy.Residual.FixedField
