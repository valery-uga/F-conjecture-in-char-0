import TagFine

/-! The two square families meet at the same place. -/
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
variable {T : Table Ground} {p x s t r j : ℕ} {τ δ η : ℝ} {a b : Ground}
  {f g : ↥(sites s) → T.Point → ℝ} {B : T.Active → Prop}

def emptyAt (T : Table Ground) (B : T.Active → Prop) (f : ↥(sites s) → T.Point → ℝ)
    (τ : ℝ) (i : T.Active) := B i ∧ ¬∃ v, τ ≤ atCore T (f v) i

theorem combine_cover (hf : mass T.wt (emptyAt T B f τ) ≤ η)
    (hg : mass T.wt (emptyAt T B g τ) ≤ η)
    (agree : mass T.wt (conflict T (fun i => Cert (plane p) (T.colors i)) f g τ) ≤ δ)
    (sub : ∀ i, B i → Cert (plane p) (T.colors i))
    {y : ↥(sites s) → T.Point → ℝ} {L : ℝ}
    (joined : (∑ i, mass T.wt (clipEvent T (f i) (g i) (y i) τ L)) ≤ δ/16) :
    mass T.wt (emptyAt T B y (τ/(2*L))) ≤ 2*η+2*δ := by
  have h := (mass_exists_le T.wt T.wt_nn (fun v => clipEvent T (f v) (g v) (y v) τ L)).trans joined
  have pos : 0 ≤ δ := (mass_nn T.wt_nn _).trans agree
  refine (mass_mono T.wt_nn ?_).trans
    ((mass_or T.wt_nn (mass_or T.wt_nn hf hg) (mass_or T.wt_nn agree h)).trans
      (by linarith only [pos]))
  rintro i ⟨on,no⟩
  by_cases hit : ∃ v, τ ≤ atCore T (f v) i
  · by_cases hit' : ∃ v, τ ≤ atCore T (g v) i
    · obtain ⟨v,hv⟩ := hit
      obtain ⟨w,hw⟩ := hit'
      by_cases eq : v = w
      · subst w
        exact .inr (.inr ⟨v,hv,hw,lt_of_not_ge (fun e => no ⟨v,e⟩)⟩)
      exact .inr (.inl ⟨sub i on,v,w,eq,hv,hw⟩)
    exact .inl (.inr ⟨on,hit'⟩)
  exact .inl (.inl ⟨on,hit⟩)

theorem square_to_constant (big : primeP ≤ r) (dep : E (E r) ≤ jump (j+6) r)
    (h : Family T f (squareTests s r (jump (j+6) r) a) η) (nn : 0 ≤ η) :
    Family T f (singles moveConst (sites s) (E (E r)) r) η :=
  Positive.Family.relax T h nn le_rfl (fun _ =>
    (add_mono _ _ dep (primeP_prime.pos.trans_le big) le_rfl).trans Finset.subset_union_left)

theorem indexed_difference (j : ℕ) (core : Core T) (big : primeP ≤ x) (early : p+2 ≤ x)
    (paid : frameSize x ≤ t) (room : t ≤ actionDepth)
    (lo : LinearChild.loss x ≤ τ) (hi : τ ≤ 1)
    (cost : LinearChild.loss x ≤ δ) (one : δ ≤ 1)
    (late : E t ≤ r) (low : s ≤ r)
    (rate : LinearChild.loss t ≤ Signed.level τ δ) (target : LinearChild.loss t ≤ η)
    (hf : Family T f (squareTests s r (jump (j+6) r) a) (LinearChild.loss (E t)))
    (hg : Family T g (squareTests s r (jump (j+6) r) b) (LinearChild.loss (E t)))
    (sub : ∀ i, B i → Cert (plane p) (T.colors i)) {err : ℝ}
    (cf : mass T.wt (emptyAt T B f (Signed.level τ δ)) ≤ err)
    (cg : mass T.wt (emptyAt T B g (Signed.level τ δ)) ≤ err) :
    ∃ y : ↥(sites s) → T.Point → ℝ,
      placed T (difference a b) s (jump j (E (E r))) (E (E r)) (2*η) y ∧
      Family T y (singles moveConst (sites s) (jump j (E (E r))) (E (E r))) η ∧
      mass T.wt (emptyAt T B y (Signed.beta (Signed.level τ δ) δ)) ≤ 2*err+2*δ := by
  have high := (Residual.FixedField.frame_big big).trans paid
  have nn := (LinearChild.pos (high.trans (E.grows _))).le
  have hr := high.trans ((E.grows _).trans late)
  have dep : E (E r) ≤ jump (j+6) r :=
    (Price.budget (E_le_jump 0 _)).trans (jump_order (by omega) _)
  have agree := fine_conflict core big early paid room lo hi cost one late low
    (square_to_constant hr dep hf nn) (square_to_constant hr dep hg nn)
  have s1 := (Signed.level_bounds ((LinearChild.pos big).trans_le lo) hi
    ((LinearChild.pos big).trans_le cost) one).2
  have fee := (WordEst.inv_mono (p100 big) ((Residual.FixedField.frame_le _).trans paid)).trans cost
  obtain ⟨y,mov,cn,clip⟩ := combine_squares (j:=j) a b high late rate s1 fee one target hf hg
  exact ⟨y,mov,cn,combine_cover cf cg agree sub clip⟩

#print axioms indexed_difference
end ConcreteF.Windows.Regular
