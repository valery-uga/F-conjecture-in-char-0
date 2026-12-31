import TailJoinPrice

/-! Continuation version of TagSquareDifference. Only the depth of subsequent requests depends on the tail. -/
open scoped Classical BigOperators
open RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.Physical ConcreteF.TriEnergy ConcreteF.Motions
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.TriEnergy.Positive (Family singles)
open ConcreteF.TriEnergy.Signed (moveConst add_mono)
open RatFunc (C X)
open ExplicitCurve (P E)
noncomputable section
namespace ConcreteF.Windows.Regular
set_option maxHeartbeats 850000
set_option maxRecDepth 4400
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

open ConcreteF.Windows
variable (K : ExplicitCurve.Size)
variable {T : Table Ground} {s r t j : ℕ} {τ δ η : ℝ}
    {f g : ↥(sites s) → T.Point → ℝ}

theorem combine_squares_tail (a b : Ground) (big : primeP ≤ t) (late : E t ≤ r)
    (ht : LinearChild.loss t ≤ τ) (ht1 : τ ≤ 1)
    (hd : LinearChild.loss t ≤ δ) (hd1 : δ ≤ 1) (he : LinearChild.loss t ≤ η)
    (hf : Family T f (squareTests s r (rise K (j+6) r) a) (LinearChild.loss (E t)))
    (hg : Family T g (squareTests s r (rise K (j+6) r) b) (LinearChild.loss (E t))) :
    ∃ y : ↥(sites s) → T.Point → ℝ,
      placed T (difference a b) s (rise K j (E (E r))) (E (E r)) (2*η) y ∧
      Family T y (singles moveConst (sites s) (rise K j (E (E r))) (E (E r))) η ∧
      (∑ i, mass T.wt (clipEvent T (f i) (g i) (y i) τ (Signed.clipSize τ δ))) ≤ δ/16 := by
  have hi := big.trans (E.grows _)
  have keep := Positive.Family.relax T hg (LinearChild.pos hi).le le_rfl
    (Y := singles (squareMove b) (sites s) (rise K (j+6) r) r) (fun _ => Finset.subset_union_right)
  have comm (i : ↥(sites s)) (y) (hy : y ∈ squareTests s r (rise K (j+6) r) a i) (l) :
      Commute y (squareMove b l) := by
    rcases Finset.mem_union.mp hy with h|h
    · obtain ⟨q,_,_,rfl⟩ := (placeShifts_mem _ _).mp h
      exact square_comm b q l
    obtain ⟨q,_,_,rfl⟩ := (placeShifts_mem _ _).mp h
    exact JointWindow.shift_commute _ _ _ _
  obtain ⟨y,out,cov⟩ := JointWindow.join_at_tail K (h := (X-C b)^2) (j+1) big late ht ht1 hd hd1 he hf keep comm
  have nn := ((LinearChild.pos big).trans_le he).le
  have high := hi.trans late
  have dep : rise K j (E (E r)) ≤ rise K (j+6) r :=
    ((rise K j).mono (Price.budget (E_le_jump 0 r))).trans (rise_after K (by omega) (by omega))
  have extra : rise K j (E (E r)) + 9 ≤ rise K (j+1) (E (E r)) :=
    rise_prep K ((p100 high).trans ((E.grows _).trans (E.grows _))) (by omega)
  refine ⟨y,?_,Positive.Family.relax T out nn le_rfl (fun _ =>
    (add_mono _ _ dep (primeP_prime.pos.trans_le high) ((E.grows _).trans (E.grows _))).trans
      (Finset.subset_union_left.trans Finset.subset_union_right)),cov⟩
  rw [two_mul]
  apply Matching.factor_family T out out nn nn
  intro i v hv
  obtain ⟨q,mem,near,rfl⟩ := (placeShifts_mem _ _).mp hv
  refine ⟨squareMove a q,Finset.mem_union_right _ (Finset.mem_union_right _ ?_),
    squareMove b (-q),Finset.mem_union_left _ ?_,?_⟩
  · exact (placeShifts_mem _ _).mpr ⟨q,opSet_mono _ dep mem,fun u hu => (near u hu).trans
      (WordEst.inv_mono (p100 high) ((E.grows _).trans (E.grows _))),rfl⟩
  · refine (placeShifts_mem _ _).mpr ⟨-q,?_,?_,rfl⟩
    · rw [map_neg]
      exact opSet_mono _ (by omega) (opSet_neg mem)
    intro v h
    rw [AbsoluteValue.map_neg]
    exact near v h
  rw [difference,squareMove,squareMove,Row.motion,Row.motion,Row.motion,←translation_add,map_neg]
  congr 1
  ring


#print axioms combine_squares_tail
end ConcreteF.Windows.Regular
