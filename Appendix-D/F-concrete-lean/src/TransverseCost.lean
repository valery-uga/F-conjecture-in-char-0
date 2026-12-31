import Transverse

/-!
# The transverse exclusion on bounded translation tests

The two shifts can be chosen after the desired mass and level.
The estimate is independent of the coordinates of either direction.
Only the negative tests for the sum of the two directions are needed.
-/
open scoped Classical
open ExplicitCurve (E P)
open ConcreteF.Final ConcreteF.TriEnergy
open ConcreteF.CRT (Within)
open ConcreteF.Windows.Regular
open ConcreteF.TriEnergy.Signed (Places atCore)
open ConcreteF.TriEnergy.Residual.FixedField (sites width)
open ConcreteF.JointWindow (Valid UnitVector Across)
open ConcreteF.Child (rate reps)
noncomputable section
namespace ConcreteF.Transverse
set_option maxHeartbeats 1100000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

variable {t x : ℕ} {β τ η : ℝ} {T : Table Ground}
  {W : T.Active → Prop} {f g : T.Point → ℝ}
  {h l y : RatFunc Ground} {c : Fin 4}

theorem parameters (big : primeP ≤ t) (bp : (t:ℝ)⁻¹ ≤ β) (b1 : β ≤ 1)
    (tp : (t:ℝ)⁻¹ ≤ τ) (t1 : τ ≤ 1) :
    ∃ η, Valid β τ η ∧ 2*η ≤ rate β (JointWindow.level β τ) ∧
      reps β (JointWindow.level β τ) ≤ E t ∧ JointWindow.steps β τ η ≤ E t ∧
      (E t:ℝ)⁻¹ ≤ 4*JointWindow.step β τ η := by
  have large := huge big
  have b := Rate.small big bp
  have a := Rate.small big tp
  have p : Valid β τ 1 := ⟨b.pos,b1,a.pos,t1,zero_lt_one,le_rfl⟩
  have lv := level_cost big b a p
  have er := (b.multiply lv).by_num (n:=8) 8 (by norm_num) (by decide) (by omega)
  have v : Valid β τ (β*JointWindow.level β τ/8) :=
    ⟨b.pos,b1,a.pos,t1,er.pos,by
      have le := mul_le_one₀ b1 lv.pos.le (p.smaller.trans t1)
      linarith only [le]⟩
  have r := rate_cost big b a er v
  have one := Within.start (by omega : 2 ≤ t) (by omega : 1 ≤ t)
  refine ⟨_,v,by unfold rate; linarith, (Child.reps_cost big b lv).pay
    (by apply Nat.le_trans _ large; decide),
    (r.ceil.add one).pay (by apply Nat.le_trans _ large; decide),
    (r.lower (by apply Nat.le_trans _ large; decide)).trans ?_⟩
  exact (pow_le_of_le_one v.step_pos.le v.step_unit (by decide : (2:ℕ) ≠ 0)).trans
    (by linarith only [v.step_pos])

theorem budget_paid (big : primeP ≤ x) (m : JointWindow.steps β τ η ≤ x) :
    JointWindow.budget β τ η (E (E x)+1) ≤ E (E (E x)) := by
  have l := p100 big
  have b := (E.grows x).trans (E.grows _)
  have z := Within.start (by omega : 2 ≤ E (E x)) (le_refl _)
  exact ((z.add (z.weaken (by omega : 1 ≤ E (E x)))).add
    ((z.weaken (by omega : 3 ≤ E (E x))).mul (z.weaken (m.trans b)))).pay (by omega)

theorem actual (big : primeP ≤ t) (early : E t ≤ x)
    (bp : (t:ℝ)⁻¹ ≤ β) (b1 : β ≤ 1)
    (tp : (t:ℝ)⁻¹ ≤ τ) (t1 : τ ≤ 1)
    (ban : Avoid T W y (h+l) c (E (E x)+2))
    (hf : UnitVector T f) (hg : UnitVector T g)
    (df : Across T f (Row.motion h) (sites x) (width x) (E (E (E x))) ((E t:ℝ)⁻¹))
    (dg : Across T g (Row.motion l) (sites x) (width x) (E (E (E x))) ((E t:ℝ)⁻¹)) :
    mass T.wt (fun i => W i ∧ τ ≤ atCore T f i ∧ τ ≤ atCore T g i) ≤ 2*β := by
  obtain ⟨η,v,err,m,j,q⟩ := parameters big bp b1 tp t1
  have b := (big.trans (E.grows _)).trans early
  have w := TriEnergy.Residual.FixedField.width_pos b
  have sample := Child.samples_add (b.trans (E.grows _))
    (S:=sites x) (fun p hp => Child.samples_cap (E x) p
      (TriEnergy.Residual.FixedField.sites_mono (E.grows _) hp))
    (Child.samples_shrink b (j.trans early)) (m.trans (early.trans
      ((E.grows _).trans (P.grows _))))
  have d := budget_paid b (j.trans early)
  exact two ban v w err sample hf hg
    (df.weaken (Finset.Subset.refl _) le_rfl d q)
    (dg.weaken (Finset.Subset.refl _) le_rfl d q)

#print axioms parameters
#print axioms actual
end ConcreteF.Transverse
