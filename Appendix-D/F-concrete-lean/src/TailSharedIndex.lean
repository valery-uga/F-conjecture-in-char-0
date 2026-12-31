import TailSquareDifference

/-! Continuation version of TagSharedIndex. Only the depth of subsequent requests depends on the tail. -/
open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.Physical ConcreteF.TriEnergy ConcreteF.Motions
open ConcreteF.TriEnergy.Residual.FixedField (sites frameSize)
open ConcreteF.TriEnergy.Positive (Family singles conflict)
open ConcreteF.TriEnergy.Signed (atCore moveConst add_mono)
open ExplicitCurve (E)
noncomputable section
namespace ConcreteF.Windows.Regular
set_option maxHeartbeats 850000
set_option maxRecDepth 4800
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
open ConcreteF.Windows
variable (K : ExplicitCurve.Size)
variable {T : Table Ground} {p x s t r j : ℕ} {τ δ η : ℝ} {a b : Ground}
  {f g : ↥(sites s) → T.Point → ℝ} {B : T.Active → Prop}

theorem square_constant_tail (big : primeP ≤ r) (dep : E (E r) ≤ rise K (j+6) r)
    (h : Family T f (squareTests s r (rise K (j+6) r) a) η) (nn : 0 ≤ η) :
    Family T f (singles moveConst (sites s) (E (E r)) r) η :=
  Positive.Family.relax T h nn le_rfl (fun _ =>
    (add_mono _ _ dep (primeP_prime.pos.trans_le big) le_rfl).trans Finset.subset_union_left)

theorem indexed_difference_tail (j : ℕ) (core : Core T) (big : primeP ≤ x) (early : p+2 ≤ x)
    (paid : frameSize x ≤ t) (room : t ≤ actionDepth)
    (lo : LinearChild.loss x ≤ τ) (hi : τ ≤ 1)
    (cost : LinearChild.loss x ≤ δ) (one : δ ≤ 1)
    (late : E t ≤ r) (low : s ≤ r)
    (rate : LinearChild.loss t ≤ Signed.level τ δ) (target : LinearChild.loss t ≤ η)
    (hf : Family T f (squareTests s r (rise K (j+6) r) a) (LinearChild.loss (E t)))
    (hg : Family T g (squareTests s r (rise K (j+6) r) b) (LinearChild.loss (E t)))
    (sub : ∀ i, B i → Cert (plane p) (T.colors i)) {err : ℝ}
    (cf : mass T.wt (emptyAt T B f (Signed.level τ δ)) ≤ err)
    (cg : mass T.wt (emptyAt T B g (Signed.level τ δ)) ≤ err) :
    ∃ y : ↥(sites s) → T.Point → ℝ,
      placed T (difference a b) s (rise K j (E (E r))) (E (E r)) (2*η) y ∧
      Family T y (singles moveConst (sites s) (rise K j (E (E r))) (E (E r))) η ∧
      mass T.wt (emptyAt T B y (Signed.beta (Signed.level τ δ) δ)) ≤ 2*err+2*δ := by
  have high := (Residual.FixedField.frame_big big).trans paid
  have nn := (LinearChild.pos (high.trans (E.grows _))).le
  have hr := high.trans ((E.grows _).trans late)
  have dep : E (E r) ≤ rise K (j+6) r :=
    (Price.budget (E_le_jump 0 _)).trans ((rise_ge K _ _).trans (rise_order K (by omega) _))
  have agree := fine_conflict core big early paid room lo hi cost one late low
    (square_constant_tail K hr dep hf nn) (square_constant_tail K hr dep hg nn)
  have s1 := (Signed.level_bounds ((LinearChild.pos big).trans_le lo) hi
    ((LinearChild.pos big).trans_le cost) one).2
  have fee := (WordEst.inv_mono (p100 big) ((Residual.FixedField.frame_le _).trans paid)).trans cost
  obtain ⟨y,mov,cn,clip⟩ := combine_squares_tail K (j:=j) a b high late rate s1 fee one target hf hg
  exact ⟨y,mov,cn,combine_cover cf cg agree sub clip⟩


#print axioms indexed_difference_tail
end ConcreteF.Windows.Regular
