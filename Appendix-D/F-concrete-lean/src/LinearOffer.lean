import LinearCases

/-!
# A translation witness for all regular rows in a linear direction

The requested level can be fixed using the input sizes p and b before
selecting the required drift. Terms for degeneracies may be the zero
function. The final norm is at most one.
-/
open scoped Classical
open ExplicitCurve (H E P Size)
open RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.Windows ConcreteF.Physical
open ConcreteF.SecondChart (gT)
open ConcreteF.JointWindow (UnitVector Across)
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.Confine (share weight_law weight_unit weight_drift)
noncomputable section
namespace ConcreteF.LinearChild
set_option maxHeartbeats 1450000
set_option maxRecDepth 4700
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

variable {T : Table Ground} {p b u t r : ℕ} {η : ℝ} {h : RatFunc Ground}

theorem at_chart (core : Core T) (K : Size) (big : primeP ≤ b)
    (old : p ≤ b) (grow : jump 104 b ≤ u) (paid : u ≤ actionDepth)
    (early : E u ≤ t) (low : E t ≤ r) (req : loss t ≤ η) (one : η ≤ 1)
    (lin : isSection h) (small : h ∈ opSet omegaK u)
    (both : ∀ j : Option (Menu p), Window T u (chart j) r (H 5 K r) (loss u) (loss (E t)))
    (j : Menu p) :
    ∃ f : T.Point → ℝ, UnitVector T f ∧
      Across T f (Row.motion h) (sites (E (E r))) (E (E r):ℝ)⁻¹ (K (E (E r))) (2*η) ∧
      mass T.wt (fun i => active T j i ∧ f (row T T.core i) < joinLevel u) ≤ 35*loss b := by
  have bu := ((jump 104).grows _).trans grow
  have ub := big.trans bu
  by_cases ok : good j
  · have v := both (some j)
    change Window T u (frameOf j) _ _ _ _ at v
    rw [selected j ok] at v
    obtain ⟨f,unit,motion,except⟩ := combine K ub early low req one ok
      (short j.2.1 (old.trans bu)) (short j.2.2 (old.trans bu)) lin small (both none) v
    have base := branch core big old grow paid j
    rw [selected j ok] at base
    have price : 32*loss b + 3*loss u ≤ 35*loss b := by
      unfold loss
      linarith only [WordEst.inv_mono (Regular.p100 big) bu]
    refine ⟨f,unit,motion,(mass_mono T.wt_nn ?_).trans ((mass_or T.wt_nn base except).trans price)⟩
    rintro i ⟨hit,lo⟩
    by_cases yes : shared T u (gT ok) i
    · exact .inr ⟨yes,lo⟩
    exact .inl ⟨hit,yes⟩
  have e := (pos (ub.trans ((E.grows _).trans early))).trans_le req
  refine ⟨0,Pencil.unit_zero _,fun _ _ => ?_,?_⟩
  · rw [shift_zero,sub_zero,rootNorm_zero]
    positivity
  have none (i) : ¬ (active T j i ∧ (0:T.Point → ℝ) (row T T.core i) < joinLevel u) :=
    fun v => ok v.1.2.1
  simp only [mass,flag_false (none _),mul_zero,Finset.sum_const_zero]
  exact mul_nonneg (by norm_num) (pos big).le

def level (p u : ℕ) := joinLevel u/(Fintype.card (Menu p):ℝ)

theorem all (core : Core T) (K : Size) (big : primeP ≤ b)
    (old : p+9 ≤ b) (grow : jump 104 b ≤ u)
    (early : E u ≤ t) (req : loss t ≤ η) (one : η ≤ 1)
    (lin : isSection h) (small : h ∈ opSet omegaK u)
    (many : Fintype.card (Option (Menu p)) ≤ ExplicitCurve.count (E t))
    (room : H 9 (H 5 K) (E t) ≤ actionDepth) :
    ∃ s, t ≤ s ∧ K s ≤ H 9 (H 5 K) (E t) ∧ ∃ f : T.Point → ℝ, UnitVector T f ∧
      Across T f (Row.motion h) (sites s) (s:ℝ)⁻¹ (K s) (2*η) ∧
      mass T.wt (fun i => Cert (plane p) (T.colors i) ∧ f (row T T.core i) < level p u) ≤
        (Fintype.card (Menu p):ℝ)*(35*loss b) := by
  let _ := populated p
  have bu := ((jump 104).grows _).trans grow
  have ub := big.trans bu
  have ut := (E.grows u).trans early
  have ue := ut.trans (E.grows _)
  have paid := ue.trans (((H 9 (H 5 K)).grows _).trans room)
  have a := (top (ub.trans ue))
  obtain ⟨r,er,price,both⟩ := synchronized core ub (@chart p) (charts (by omega))
    (H 5 K) (le_refl _) (top ub) a ue (le_refl _) many room
  choose f hv dr miss using at_chart core K big (by omega : p ≤ b) grow paid early er req one lin small both
  have kd : K (E (E r)) ≤ H 5 K r := by
    have m := ((E.mono (Pencil.E_size K 0 r)).trans (Pencil.E_size K 0 _)).trans
      (Pencil.twice_size K 0 _)
    have l := (K.mono m).trans (ExplicitCurve.pays_call (H 1) K _)
    exact l.trans ((Pencil.twice_size K 1 _).trans (ExplicitCurve.levels_mono (by decide) _ _))
  refine ⟨E (E r),(E.grows _).trans (er.trans ((E.grows _).trans (E.grows _))),
    kd.trans price,mix T (share (Menu p)) f,weight_unit hv,fun _ h => weight_drift hv _
      (fun j => dr j _ h),?_⟩
  let L := fun j i => active T j i ∧ f j (row T T.core i) < joinLevel u
  refine (Pencil.mass_pos T.wt_nn ?_).trans ((mass_exists_le _ T.wt_nn L).trans ?_)
  · rintro i pos ⟨cert,lo⟩
    obtain ⟨j,yes⟩ := choose core (old.trans (bu.trans paid)) i pos cert
    have cap (z : T.Point) : f j z / (Fintype.card (Menu p):ℝ) ≤ mix T (share (Menu p)) f z := by
      rw [div_eq_mul_inv,mul_comm]
      exact Finset.single_le_sum (f := fun k => share (Menu p) k * f k z)
        (fun k _ => mul_nonneg ((weight_law _).nn k) ((hv k).nn _)) (Finset.mem_univ j)
    exact ⟨j,yes,(div_lt_div_iff_of_pos_right
      (by positivity : (0:ℝ) < Fintype.card (Menu p))).mp ((cap _).trans_lt lo)⟩
  refine (Finset.sum_le_sum (fun i _ => miss i)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

#print axioms all
end ConcreteF.LinearChild
