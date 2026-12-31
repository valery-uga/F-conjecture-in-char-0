import PoleUniform

/-! A finite list of candidate pole charts, independent of the final drift. -/
open scoped Classical
open RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.Physical ConcreteF.Motions
open ConcreteF.LinearChild (loss pos top)
open ExplicitCurve (P E)
open RatFunc (C X)
noncomputable section
namespace ConcreteF.Windows.PoleWork
set_option maxHeartbeats 1050000
set_option maxRecDepth 4600
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {T : Table Ground} {p x : ℕ}
open LinearChild (Window synchronized joinLevel triangle shared)
open ConcreteF.JointWindow (UnitVector Across)
open ConcreteF.Confine (share weight_law weight_unit weight_drift)
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ExplicitCurve (H Size)
variable {t : ℕ} {η : ℝ}

def threshold (x : ℕ) := joinLevel (fullDepth x)/(Fintype.card (Index (depth x)):ℝ)

theorem uniform (core : Core T) (K : Size) (big : primeP ≤ p) (le : p ≤ x)
    (room : jump 561 x ≤ actionDepth)
    (early : E (fullDepth x) ≤ t) (req : loss t ≤ η) (one : η ≤ 1)
    (pay : H 9 (H 5 K) (E t) ≤ actionDepth) :
    ∃ s, t ≤ s ∧ K s ≤ H 9 (H 5 K) (E t) ∧ ∃ f : T.Point → ℝ, UnitVector T f ∧
      Across T f (Row.motion pole) (sites s) (s:ℝ)⁻¹ (K s) (2*η) ∧
      mass T.wt (fun i => childAt T p i ∧ f (row T T.core i) < threshold x) ≤ 18*loss x := by
  let _ := populated (depth x)
  have high := big.trans le
  have ub := high.trans (before high)
  have ut := (E.grows _).trans early
  have ue := ut.trans (E.grows _)
  have a := top (ub.trans ue)
  have c := prices high
  have count := c.2.1.trans ((Nat.le_add_right _ 2).trans
    (c.2.2.1.trans (c.2.2.2.1.trans ue)))
  have many : Fintype.card (Option (Index (depth x))) ≤ ExplicitCurve.count (E t) := by
    rw [Fintype.card_option]
    exact (Nat.add_le_add count le_rfl).trans (ExplicitCurve.count_ge _)
  obtain ⟨r,er,price,both⟩ := synchronized core ub (mapAt x) (chart_bound high)
    (H 5 K) le_rfl (top ub) a ue le_rfl many pay
  choose f hv dr miss using one_window core K big le room early er req one both
  have kd : K (E (E r)) ≤ H 5 K r := by
    have m := ((E.mono (Pencil.E_size K 0 r)).trans (Pencil.E_size K 0 _)).trans
      (Pencil.twice_size K 0 _)
    have l := (K.mono m).trans (ExplicitCurve.pays_call (H 1) K _)
    exact l.trans ((Pencil.twice_size K 1 _).trans (ExplicitCurve.levels_mono (by decide) _ _))
  refine ⟨E (E r),(E.grows _).trans (er.trans ((E.grows _).trans (E.grows _))),
    kd.trans price,mix T (share (Index (depth x))) f,weight_unit hv,fun _ h => weight_drift hv _
      (fun j => dr j _ h),?_⟩
  let L := fun j i => triangle T (candidate j).chart p i ∧ f j (row T T.core i) < joinLevel (fullDepth x)
  have total := (mass_exists_le _ T.wt_nn L).trans
    ((Finset.sum_le_sum (fun j _ => miss j)).trans
      (show (∑ _ : Index (depth x), 11*loss (firstDepth x)) ≤ loss x by
        rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; exact sum_budget high))
  have start : depth x+2 ≤ actionDepth :=
    ((Nat.add_le_add le_rfl (by decide : 2 ≤ 3)).trans c.1).trans
      ((jump_order (by decide : 130 ≤ 561) _).trans room)
  have bad := recurrence core big le ((Nat.le_add_right _ 2).trans start)
  refine (Pencil.mass_pos T.wt_nn ?_).trans
    ((mass_or T.wt_nn bad total).trans_eq (by ring))
  rintro i pos ⟨on,lo⟩
  by_cases yes : Recur (T.colors i) (depth x)
  · obtain ⟨j,active⟩ := hit core pos on yes start
    have cap (z : T.Point) : f j z / (Fintype.card (Index (depth x)):ℝ) ≤
        mix T (share (Index (depth x))) f z := by
      rw [div_eq_mul_inv,mul_comm]
      exact Finset.single_le_sum (f := fun k => share (Index (depth x)) k * f k z)
        (fun k _ => mul_nonneg ((weight_law _).nn k) ((hv k).nn _)) (Finset.mem_univ j)
    exact Or.inr ⟨j,active,(div_lt_div_iff_of_pos_right
      (by positivity : (0:ℝ) < Fintype.card (Index (depth x)))).mp ((cap _).trans_lt lo)⟩
  exact Or.inl ⟨on.2,yes⟩

#print axioms uniform
end ConcreteF.Windows.PoleWork
