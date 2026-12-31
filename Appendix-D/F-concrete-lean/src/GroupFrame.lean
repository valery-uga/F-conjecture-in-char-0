import GroupTorus

/-! Conjugation of the polynomial translation group. -/
open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.Motions
open RationalSections.Localization (AllPlaces placeNorm)
open RationalSections.LabelHeight (sub sub_const sub_var)
open RatFunc (C X)
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
open ConcreteF.JointWindow (Layers)
open ConcreteF.TriEnergy.Positive (Family)
open ConcreteF.TriEnergy.Signed (clipSize)
open LinearChild (loss)
open ExplicitCurve (E)
variable {I : Type} {Y : I → Finset (Posn Ground)} {D : I → AllPlaces Ground}
variable {d : ℕ} {R : Ground → Posn Ground}
open ConcreteF.SecondChart
open ConcreteF.TwoCenter (dilation dilation_apply)
open Regular (parentRow)
open RationalSections.LabelHeight (sub_comp)
variable {y z : Pt Ground} {v : AllPlaces Ground} {ρ : ℝ} {g : Posn Ground}

def affineOps (y z : Pt Ground) (v : AllPlaces Ground) (d : ℕ) (ρ : ℝ) :=
  axisSet (baseAt y) v d ρ ∪ torus y z v d ρ

theorem base_normal {t : Ground} (ht : C t ∈ opSet omegaK d) (nt : placeNorm v t ≤ 1) :
    Normalizes v d (baseAt y t) :=
  ⟨1,t,1,C (-(t*y.1)),fun x => by rw [baseAt_apply,map_one,one_mul],
    by rw [Units.val_one,map_one]; exact opSet_one _ _,ht,by rw [map_one]; exact opSet_one _ _,
    by rw [Units.val_one,map_one]; norm_num,nt,by rw [map_one]; norm_num⟩

theorem dilation_normal {t : Groundˣ} (ht : C t.val ∈ opSet omegaK d)
    (nt : placeNorm v t.val ≤ 2) : Normalizes v d (dilation (sec y) t) :=
  ⟨1,0,t.val,sec y-C t.val*sec y,fun x => by
    rw [dilation_apply,sub_one_zero]; ring,
    by rw [Units.val_one,map_one]; exact opSet_one _ _,by rw [map_zero]; exact opSet_zero _ _,ht,
    by rw [Units.val_one,map_one]; norm_num,by rw [map_zero]; norm_num,nt⟩

theorem row_normal {t : Groundˣ} (ht : C t.val ∈ opSet omegaK d)
    (nt : placeNorm v (t.val-1) ≤ ρ) (lo : ρ ≤ 1/2)
    (hm : C (sideM y z) ∈ opSet omegaK d) (fee : 2*ρ*placeNorm v (sideM y z) ≤ 1) :
    Normalizes v (d+3) (parentRow y z t) := by
  let c := (1-(t⁻¹).val)*(-sideM y z)
  have inv : C (t⁻¹).val ∈ opSet omegaK (d+1) := by
    rw [Units.val_inv_eq_inv_val,map_inv₀]
    exact opSet_inv ht
  have h : placeNorm v ((t⁻¹).val-1) ≤ 2*ρ := by rw [Units.val_inv_eq_inv_val]; exact near_inv _ nt lo
  refine ⟨t⁻¹,c,t.val,C ((1-t.val)*sideC y z),fun x => ?_,
    opSet_mono _ (by omega) inv,?_,opSet_mono _ (by omega) ht,?_,?_,near_two _ nt (by linarith)⟩
  · rw [parentRow,Child.row_apply,Child.base_apply]
  · unfold c
    rw [map_mul,map_neg,map_sub,map_one]
    exact opSet_mul (opSet_sub (opSet_one _ _) inv) (opSet_mono _ (Nat.le_succ _) (opSet_neg hm))
  · exact near_two _ h (by linarith only [lo])
  unfold c
  rw [map_mul,map_neg_eq_map]
  exact (mul_le_mul_of_nonneg_right (near_flip _ h) ((placeNorm v).nonneg _)).trans fee

#print axioms row_normal
end ConcreteF.Windows.Observe
