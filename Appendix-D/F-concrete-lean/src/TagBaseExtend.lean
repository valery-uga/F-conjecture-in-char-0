import VecClipJoin
import TagBaseShift

/-! Add the translations of the base to one horizontal side family. -/
open scoped Classical NumberField
open NumberField RationalSections RationalSections.Localization RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.Physical ConcreteF.TriEnergy ConcreteF.Motions
open ConcreteF.TriEnergy.Residual.FixedField
open ConcreteF.TriEnergy.Signed (atCore moveConst targets workPrecision workError)
open ConcreteF.JointWindow (UnitVector Across)
open ExplicitCurve (H E P Size)
noncomputable section
namespace ConcreteF.Windows.Regular
set_option maxHeartbeats 1000000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

variable {T : Table Ground} {p x r s w : ℕ} {τ δ η : ℝ}
    {f : ↥(sites s) → T.Point → ℝ} {g : T.Point → ℝ}

def shiftTests (s b n : ℕ) (v : ↥(sites s)) :=
  placeShifts moveConst {v.val} n b ∪ placeShifts baseShift {v.val} n b

def rowTests (s b n : ℕ) (i : Fin 2) (v : ↥(sites s)) :=
  shiftTests s b n v ∪ Signed.extMul (Tree.pairAction Ground i) {v.val} (cutWindow s) n

theorem extend_base (K : Size) (core : Core T)
    (big : primeP ≤ x) (early : p+2 ≤ x) (price : frameSize x ≤ r) (fit : r ≤ actionDepth)
    (high : primeP ≤ s) (low : E s ≤ w) (endAt : w ≤ r)
    (ht : LinearChild.loss x ≤ τ) (ht1 : τ ≤ 1) (hd : LinearChild.loss x ≤ δ)
    (hd1 : δ ≤ 1) (hη : LinearChild.loss r ≤ η)
    (i : Fin 2)
    (inp : Positive.Family T f (targets moveConst (Tree.pairAction Ground i) (sites s)
      (cutWindow s) (H 0 K r) w) (workPrecision τ δ (starRate x) η))
    (hg : UnitVector T g)
    (dg : Across T g baseShift (sites r) (r:ℝ)⁻¹ (H 0 K r) (2*workError τ δ (starRate x) η)) :
    ∃ b, r ≤ b ∧ K b ≤ H 0 K r ∧ ∃ y : ↥(sites s) → T.Point → ℝ,
      Positive.Family T y (rowTests s b (K b) i) (2*η) ∧
      mass T.wt (fun l => Cert (plane p) (T.colors l) ∧
        (∃ v, τ ≤ atCore T (f v) l) ∧ τ ≤ atCore T g l ∧
        ¬∃ v, Signed.level τ δ ≤ atCore T (y v) l) < δ := by
  have xr := (frame_le x).trans price
  have hr := big.trans xr
  have pos := primeP_prime.pos.trans_le hr
  have inv := WordEst.inv_mono (p100 big) xr
  have wd := low.trans endAt
  have sr := (E.grows s).trans wd
  have win : (r:ℝ)⁻¹ ≤ cutWindow s :=
    WordEst.inv_mono ((by decide : 100 ≤ 100).trans (precision_lower high) |>.trans
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 4))) ((cutDenom_paid high).trans wd)
  have ex := regular_exclusion big ht ht1 hd hd1 ((plane_depth p).trans (opSet_mono _ early))
    (plane_linear p) core.tests core.size (price.trans fit)
    (F := fun l => Cert (plane p) (T.colors l)) (fun _ a => a)
  have a := (LinearChild.pos big).trans_le ht
  have d := (LinearChild.pos big).trans_le hd
  have e := (LinearChild.pos hr).trans_le hη
  have err := (WordEst.inv_mono (p100 (frame_big big)) price).trans (star_precision big)
  have u := separationError_pos (Signed.level_bounds a ht1 d hd1).1
    (by positivity : 0 < δ/10^6) ((LinearChild.pos hr).trans_le err)
  obtain ⟨_,_,_,tiny,_,_⟩ := Signed.cut_rates a ht1 d hd1 u e
  have prec : 0 < workPrecision τ δ (starRate x) η := tiny
  have base : Signed.Scales baseShift (Tree.pairAction Ground i) :=
    Signed.base_motion (pairM _ i) (pairC _ i)
  have m : Signed.Moves T g (placeShifts baseShift (sites r) (H 0 K r) r)
      (2*workError τ δ (starRate x) η) := by
    intro v hv
    obtain ⟨z,hz,hwin,rfl⟩ := (placeShifts_mem _ _).mp hv
    exact dg z (Signed.mem_addWin.mpr ⟨hz,hwin⟩)
  have ax := Signed.row_motion (0:Ground) 0
  obtain ⟨b,rb,kb,y,out,keep⟩ := Positive.adaptive_carry K (million hr) hr
    ((sites_card high).trans wd) pos le_rfl (sites_mono sr)
    (fun v hv => ((sites_fin _ _).mp hv).trans (P.grows _)) win base
    (inv.trans ht) ht1 (inv.trans hd) hd1 err hη
    (fun z hz => opSet_mono _ price (star_small big z hz)) ex
    (Positive.Family.relax T inp prec.le le_rfl (fun _ => Finset.subset_union_right))
    hg.finite hg.nn hg.norm m comm_base ax.zero ax.add
    (primeP_prime.pos.trans_le (high.trans ((E.grows _).trans low))) endAt
    (Positive.Family.relax T inp prec.le le_rfl (fun _ => Finset.subset_union_left))
  refine ⟨b,rb,kb,y,?_,Positive.carry_any T out⟩
  have small : workPrecision τ δ (starRate x) η ≤ η := by
    have z : workError τ δ (starRate x) η ≤ η/20 :=
      (min_le_left _ _).trans (min_le_right _ _)
    have z1 : workError τ δ (starRate x) η ≤ 1 := (min_le_left _ _).trans
      ((min_le_left _ _).trans (by norm_num))
    have z0 : 0 < workError τ δ (starRate x) η := (Signed.cut_rates a ht1 d hd1 u e).2.1
    unfold workError at z z0 z1; exact (min_le_right _ _).trans (by nlinarith only [z,z0,z1])
  have joint := Matching.union_family T keep (Positive.family_of_signed T out) prec.le e.le
  refine Positive.Family.relax T joint (add_nonneg prec.le e.le) (by linarith only [small]) ?_
  intro v
  rw [rowTests,shiftTests,Finset.union_assoc]
  exact Finset.union_subset_union (Signed.add_mono _ _
    le_rfl
    (primeP_prime.pos.trans_le (high.trans ((E.grows _).trans low))) (endAt.trans rb))
    (Finset.Subset.refl _)

#print axioms extend_base
end ConcreteF.Windows.Regular
