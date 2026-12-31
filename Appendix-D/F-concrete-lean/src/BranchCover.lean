import BranchLists

/-!
# Four exceptional sets per ordered Hesse triple

The loss of 2^(-30) can be obtained from four estimates of 2^(-41)
on each of 432 triples. The parent completion is carried out in the
original coefficient plane. The child completion is in the normalized
chart. The intermediate lists in each call may differ with the triple.
-/
open scoped Classical BigOperators
open RationalSections RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.SecondChart ConcreteF.Physical
open ConcreteF.BranchGeometry
noncomputable section
namespace ConcreteF.Windows
set_option maxRecDepth 4096
set_option maxHeartbeats 920000

def localLoss : ℝ := 1/2^41

theorem localLoss_pos : 0 < localLoss := by norm_num [localLoss]

theorem charged_per_triple : Fintype.card TripleIndex * (localLoss + (localLoss +
    (localLoss + localLoss))) ≤ allowance := by
  norm_num [number_of_triples,localLoss,allowance]

theorem cover_positive {I : Type*} [Fintype I] {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    {P : I → Prop} {Q : TripleIndex → I → Prop}
    (cost : ∀ t, mass w (Q t) ≤ localLoss + (localLoss + (localLoss + localLoss)))
    (cover : ∀ i, 0 < w i → P i → ∃ t, Q t i) : mass w P ≤ allowance := by
  apply le_trans _ charged_per_triple
  refine le_trans ?_ ((mass_exists_le w hw Q).trans ?_)
  · refine Finset.sum_le_sum fun i _ => ?_
    rcases (hw i).eq_or_lt with h|h
    · simp only [← h,zero_mul,le_refl]
    exact mul_le_mul_of_nonneg_left (flag_mono (cover i h)) (hw i)
  refine (Finset.sum_le_sum (fun t _ => cost t)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

variable {T : Table Ground} {x y : ℕ} {a : First T x}
namespace Second
variable (b : Second a y)

def fromSide (p : b.scales.Draw) (t : TripleIndex) (i : T.Active) :=
  triangle b.scales T p t i ∧ b.scales.confined T (late b.clock) p t i

def regularSide (p : b.scales.Draw) (t : TripleIndex) (i : T.Active) :=
  ordered b.scales T p t i ∧ positive b.scales T (late b.clock) p t i

def childColors (p : b.scales.Draw) (t : TripleIndex) (i : T.Active) :=
  T.colors i ∘ gT (b.scales.good p t)

structure BranchLists (p : b.scales.Draw) (t : TripleIndex) where
  parentDepth : ℕ
  childDepth : ℕ
  lo : b.lowerPlane ≤ parentDepth
  hi : parentDepth + 7 ≤ inside y
  childRoom : childDepth ≤ out x

namespace BranchLists
variable {b} {p : b.scales.Draw} {t : TripleIndex} (z : b.BranchLists p t)

def sideFailure (i : T.Active) :=
  b.placeOdd p i ∧ b.fromSide p t i ∧ ¬ (ordered b.scales T p t i ∧
    Weak (plane z.childDepth) (b.childColors p t i))

def parentFailure (i : T.Active) :=
  b.placeOdd p i ∧ b.regularSide p t i ∧ ¬ Cert (plane z.parentDepth) (T.colors i)

def secondFailure (i : T.Active) :=
  b.placeOdd p i ∧ ordered b.scales T p t i ∧ Cert (plane z.parentDepth) (T.colors i) ∧
    ¬ Weak (plane z.childDepth) (b.childColors p t i)

def childFailure (i : T.Active) :=
  b.placeOdd p i ∧ ordered b.scales T p t i ∧ Weak (plane z.childDepth) (b.childColors p t i) ∧
    ¬ Cert (plane (out x)) (b.childColors p t i)

def anyFailure (i : T.Active) :=
  z.sideFailure i ∨ z.parentFailure i ∨ z.secondFailure i ∨ z.childFailure i

/-- These local analytic statements are still proof obligations. -/
structure Bounds : Prop where
  supported : mass T.wt z.sideFailure ≤ localLoss
  parent : mass T.wt z.parentFailure ≤ localLoss
  second : mass T.wt z.secondFailure ≤ localLoss
  child : mass T.wt z.childFailure ≤ localLoss

theorem charge (h : z.Bounds) :
    mass T.wt z.anyFailure ≤ localLoss + (localLoss + (localLoss + localLoss)) :=
  mass_or T.wt_nn h.supported (mass_or T.wt_nn h.parent (mass_or T.wt_nn h.second h.child))

theorem child_ok (i : T.Active) (odd : b.placeOdd p i)
    (ord : ordered b.scales T p t i) (q : Weak (plane z.childDepth) (b.childColors p t i))
    (good : ¬ z.anyFailure i) : Cert (plane (out x)) (b.childColors p t i) :=
  Classical.byContradiction fun bad => good (.inr (.inr (.inr ⟨odd,ord,q,bad⟩)))

theorem from_side (i : T.Active) (odd : b.placeOdd p i) (q : b.fromSide p t i)
    (good : ¬ z.anyFailure i) : b.casesAt p t i := by
  have q' : ordered b.scales T p t i ∧ Weak (plane z.childDepth) (b.childColors p t i) :=
    Classical.byContradiction fun bad => good (.inl ⟨odd,q,bad⟩)
  exact ⟨q'.1,z.child_ok i odd q'.1 q'.2 good,.inl q.2⟩

theorem from_regular (i : T.Active) (odd : b.placeOdd p i) (q : b.regularSide p t i)
    (good : ¬ z.anyFailure i) : b.casesAt p t i := by
  have cert : Cert (plane z.parentDepth) (T.colors i) :=
    Classical.byContradiction fun bad => good (.inr (.inl ⟨odd,q,bad⟩))
  have weak : Weak (plane z.childDepth) (b.childColors p t i) :=
    Classical.byContradiction fun bad => good (.inr (.inr (.inl ⟨odd,q.1,cert,bad⟩)))
  exact ⟨q.1,z.child_ok i odd q.1 weak good,.inr (b.room_parent z.lo z.hi p t cert)⟩

end BranchLists

theorem branches_of_bounds (core : Core T) (p : b.scales.Draw)
    (sup : ∀ t, ∃ z : b.BranchLists p t, z.Bounds) :
    mass T.wt (fun i => b.placeOdd p i ∧ ¬∃ t, b.casesAt p t i) ≤ allowance := by
  choose z hz using sup
  apply cover_positive T.wt_nn (Q := fun t => (z t).anyFailure) (fun t => (z t).charge (hz t))
  rintro i hw ⟨odd,no⟩
  rcases alternative b.scales (late b.clock) core p i hw odd with ⟨t,q⟩|⟨t,q⟩
  · exact ⟨t,Classical.byContradiction fun good => no ⟨t,(z t).from_side i odd q good⟩⟩
  exact ⟨t,Classical.byContradiction fun good => no ⟨t,(z t).from_regular i odd q good⟩⟩

end Second

#print axioms cover_positive
#print axioms Second.BranchLists.from_side
#print axioms Second.BranchLists.from_regular
#print axioms Second.branches_of_bounds
end ConcreteF.Windows
