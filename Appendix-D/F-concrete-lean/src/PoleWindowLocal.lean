import PoleReflection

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
open Observe.Horizontal (flip flip_apply)
open ConcreteF.Pencil (frame frameRow frame_mass frame_drift frame_colors frame_norm)
open ConcreteF.SecondChart (sec Bdd seen_three)

theorem threshold_bound (big : primeP ≤ x) :
    loss (jump 570 x) ≤ threshold x := by
  let u := fullDepth x
  let _ := populated (depth x)
  have high := big.trans (before big)
  have e := high.trans (E.grows _)
  have v := LinearChild.valid high zero_lt_one le_rfl
  have l : (E (E u):ℝ)⁻¹ ≤ joinLevel u := ObliqueMixed.level_paid e v
    (WordEst.inv_mono (Regular.p100 high) (E.grows _)) le_rfl
  have qs := prices big
  have sz := qs.2.1.trans ((Nat.le_add_right _ 2).trans (qs.2.2.1.trans qs.2.2.2.1))
  have own := (E.grows u).trans (E.grows _)
  have cost : E (E u)*Fintype.card (Index (depth x)) ≤ jump 570 x := by
    have a : E (E u) ≤ jump 562 x := Price.budget (Price.budget qs.2.2.2.2.1)
    refine (Nat.mul_le_mul a ((sz.trans own).trans a)).trans ?_
    rw [←sq]
    exact (Row.Sc.pow_le_P ((Regular.p100 e).trans ((E.grows _).trans a)) (by decide)).trans
      ((P_le_jump 0 _).trans (jump_comp (by decide) (by decide)))
  have pos : 0 < E (E u)*Fintype.card (Index (depth x)) :=
    Nat.mul_pos (primeP_prime.pos.trans_le (e.trans (E.grows _))) Fintype.card_pos
  refine (inv_anti₀ (Nat.cast_pos.mpr pos) (Nat.cast_le.mpr cost)).trans ?_
  rw [Nat.cast_mul,mul_inv,threshold,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right l (by positivity)

theorem other (core : ChartCore T) (K : Size) (big : primeP ≤ p) (le : p+2 ≤ x)
    (room : jump 561 x ≤ actionDepth)
    (early : E (fullDepth x) ≤ t) (req : loss t ≤ η) (one : η ≤ 1)
    (pay : H 9 (H 5 K) (E t) ≤ actionDepth) :
    ∃ s, t ≤ s ∧ K s ≤ H 9 (H 5 K) (E t) ∧ ∃ f : T.Point → ℝ, UnitVector T f ∧
      Across T f (Row.motion reflected) (sites s) (s:ℝ)⁻¹ (K s) (2*η) ∧
      mass T.wt (fun i => childAt T p i ∧ f (row T T.core i) < threshold x) ≤ 18*loss x := by
  have limit := primeP_prime.pos.trans_le
    (big.trans ((Nat.le_add_right _ 2).trans (le.trans (((jump 561).grows _).trans room))))
  obtain ⟨r,tr,kr,f,hf,df,miss⟩ := uniform (core.frame _ (flip_small.mono limit)) K
    (big.trans (Nat.le_add_right p 2)) le room early req one pay
  refine ⟨r,tr,kr,TriEnergy.shift T flip f,
    ⟨(show FiniteVec T f from hf.finite).shift _,shift_nonneg T _ hf.nn,fun _ => hf.upper _,
      (frame_norm T flip f).trans_le hf.norm⟩,?_,?_⟩
  · intro u hu
    rw [frame_drift T flip f (flip_motion u)]
    exact df u hu
  rw [←frame_mass] at miss
  exact (mass_mono T.wt_nn (fun i a => ⟨frame_child i a.1,a.2⟩)).trans miss

#print axioms other
end ConcreteF.Windows.PoleWork
