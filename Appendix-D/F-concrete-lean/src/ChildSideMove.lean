import ChildSidePrep
import ChildMotionDefs

/-! # A nontrivial additive return gives a bounded off-side marker -/
open scoped Classical
open ExplicitCurve (E H)
open ConcreteF.Final ConcreteF.Child ConcreteF.JointWindow
open ConcreteF.TriEnergy ConcreteF.TriEnergy.Signed
open ConcreteF.TriEnergy.Residual.FixedField (sites width)
noncomputable section
namespace ConcreteF.ChildSide
set_option maxHeartbeats 1100000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {T : Table Ground} {δ b : ℝ} {A a x p u N : ℕ}
    {c : Ground} {q : Groundˣ} {f g : T.Point → ℝ}

def missing (T : Table Ground) (D : ℕ) (B : Fin 4) (i : T.Active) :=
  T.colors i RatFunc.X = B ∧ ¬ Mark (T.colors i) 1 D B

theorem ratio_mem {r s : Groundˣ} (hr : RatFunc.C r.val ∈ opSet omegaK (E p+1))
    (hs : RatFunc.C s.val ∈ opSet omegaK (E p+1)) :
    RatFunc.C (r*s⁻¹).val ∈ opSet omegaK (E p+3) := by
  rw [Units.val_mul,Units.val_inv_eq_inv_val,map_mul,map_inv₀]
  exact opSet_mul (opSet_mono _ (Nat.le_succ _) hr) (opSet_inv hs)

variable (pair_rule : ∀ (c : Ground) (q : Groundˣ) (i : Fin 2),
  Pair (Child.trans c q i) (Tree.pairAction Ground i) (Child.turn c q i))

include pair_rule

theorem displacement (c : Ground) (q : Groundˣ) (i : Fin 2) (s t : Ground) :
    (Child.trans c q i t * (Child.trans c q i s)⁻¹)⁻¹ RatFunc.X =
    RatFunc.X + RatFunc.C (coeff c q i * (s-t)) := by
  have idn := pair_rule c q i
  have neg : Child.trans c q i (-t) = (Child.trans c q i t)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← idn.add,neg_add_cancel,idn.zero]
  rw [mul_inv_rev,inv_inv,← neg,← idn.add,← sub_eq_add_neg,Child.trans,
    Motions.baseShift_apply,RationalSections.LabelHeight.sub_var,Units.val_one,map_one,one_mul]

theorem missing_no_return (edge : Fin 2) (B : Fin 4) (hc : c ≠ 0) (ho : c ≠ 1) (hq : q ≠ 1)
    (cm : RatFunc.C c ∈ opSet omegaK u)
    (qm : RatFunc.C q.val ∈ opSet omegaK (E p+3)) (lim : x ≤ H 1 K A)
    {y : Fin N → Ground} (inj : Function.Injective y)
    (sm : ∀ i, RatFunc.C (y i) ∈ opSet omegaK (E (E x)+1))
    (i : T.Active) (hi : missing T (depth A p u) B i) :
    noReturn T (fun j => T.colors j RatFunc.X = B) (Child.trans c q edge ∘ y) i := by
  refine ⟨hi.1,?_⟩
  intro j l ne r col eq
  apply hi.2
  refine ⟨coeff c q edge * (y j-y l),
    mul_ne_zero (coeff_ne hc ho hq edge) (sub_ne_zero.mpr (inj.ne ne)),?_,?_⟩
  · have h := coeff_mem (opSet_mono omegaK (show u ≤ E p+3+u by omega) cm)
      (opSet_mono omegaK (Nat.le_add_right _ u) qm) edge
    have cap := E.mono (E.mono lim)
    rw [map_mul,map_sub]
    unfold depth
    exact opSet_mono _ (by omega : E (E x)+E p+u+9 ≤ _)
      (opSet_mul (opSet_mono _ (by omega) h) (opSet_mono _ (by omega) (opSet_sub (sm j) (sm l))))
  change T.read (row T T.core r) RatFunc.X = B at col
  rw [← eq,Table.read_act] at col
  simp only [Function.comp_apply,displacement pair_rule] at col
  exact col

theorem one_ratio (edge : Fin 2) (B : Fin 4)
    (hc : c ≠ 0) (ho : c ≠ 1) (hq : q ≠ 1)
    (cm : RatFunc.C c ∈ opSet omegaK u)
    (qm : RatFunc.C q.val ∈ opSet omegaK (E p+3)) (lim : x ≤ H 1 K A)
    (valid : Valid (beta δ b) (tau δ) (eta δ b)) (hs : (sites a).Nonempty)
    (hv : 0 < width a) (hv1 : width a ≤ 1)
    (hf : UnitVector T f)
    (df : Near T f (Tree.pairAction Ground edge) (sites a) (width a)
      (JointWindow.budget (beta δ b) (tau δ) (eta δ b) (E (E x)+1)) (needed δ b))
    {y : Fin (count δ b) → Ground} (inj : Function.Injective y)
    (mem : ∀ i, y i ∈ addWin (sites a) (shrink (beta δ b) (tau δ) (eta δ b) (width a))
        (E (E x)+1)) :
    mass T.wt (fun i => missing T (depth A p u) B i ∧ tau δ ≤ atCore T f i ∧
      tau δ ≤ atCore T (shift T (base c q) f) i) ≤ 2*beta δ b := by
  exact second_return (a:=base c q) (pair_rule c q edge) valid hs hv hv1 hf df
    (reps_pos valid.pos valid.level_pos)
    (returns_bound valid.pos valid.small valid.level_pos) y mem _
    (missing T (depth A p u) B)
    (missing_no_return pair_rule edge B hc ho hq cm qm lim inj (fun i => (mem_addWin.mp (mem i)).1))

#print axioms missing_no_return
#print axioms one_ratio
end ConcreteF.ChildSide
