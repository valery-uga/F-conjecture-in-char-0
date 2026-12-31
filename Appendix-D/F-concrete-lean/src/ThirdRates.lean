import ThirdChart
import AlignmentRates

/-!
# Uniform price for completing a third point

The outer size u covers both a change of chart and its coefficient
plane list. The parameter r absorbs all choices of a naming and four
points on the list. The scalar budget for the two dilations is
Row.maxCost t. One more E step contains both spoke constructions.
-/
open scoped Classical BigOperators
open RationalSections RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.Physical ConcreteF.Motions
open ExplicitCurve (P E)
noncomputable section
namespace ConcreteF.Windows.Third
set_option maxHeartbeats 980000
set_option maxRecDepth 4096

abbrev Index {k : Type*} [Field k] (B : Finset (RatFunc k)) :=
  Paint × ↥B × ↥B × ↥B × ↥B

variable {k : Type*} [Field k] {u r t : ℕ}

theorem index_count (B : Finset (RatFunc k)) : Fintype.card (Index B) ≤ 6*B.card^4 := by
  simp only [Index,Fintype.card_prod,Fintype.card_coe]
  exact (Nat.mul_le_mul_right _ Blocks.paint_card_le).trans_eq (by ring)

theorem count_le {B : Finset (RatFunc k)} (hu : 100 ≤ u) (card : B.card ≤ P u) :
    Fintype.card (Index B)*u ≤ P (P u) := by
  have pu : 100 ≤ P u := hu.trans (P.grows _)
  have h : 6 ≤ P u := by omega
  calc
    _ ≤ (P u * (P u)^4) * P u :=
      Nat.mul_le_mul ((index_count B).trans (Nat.mul_le_mul h (Nat.pow_le_pow_left card _)))
        (P.grows _)
    _ = (P u)^6 := by ring
    _ ≤ P (P u) := Row.Sc.pow_le_P pu (by decide)

theorem reserve (hu : 100 ≤ u) : u+u+u+17 ≤ P u := by
  have h := Row.cost_cube hu
  rw [pow_two] at h
  have ll := Nat.mul_le_mul_right u hu
  omega

theorem max_ge (t : ℕ) : t ≤ Row.maxCost t :=
  (E.grows _).trans ((E.grows _).trans (E.grows _))

structure Rates (u r t : ℕ) : Prop where
  large : primeP ≤ u
  big : 2048 ≤ u
  count : P (P u) ≤ r
  old : u+u+7 ≤ r
  row : r ≤ t
  precision : r^12 ≤ t
  back : u+u+E (Row.maxCost t)+17 ≤ jump 7 u

theorem standard (h : primeP ≤ u) : Rates u (P (P u)) (P (P (P u))) := by
  have m := Price.large h
  have hu : 100 ≤ u := by omega
  have big : 2048 ≤ u := (by decide : 2048 ≤ 2^34).trans (Price.big h)
  have up : u ≤ P (P u) := (P.grows _).trans (P.grows _)
  refine ⟨h,big,le_rfl,((show u+u+7 ≤ u+u+u+17 by omega).trans
    (reserve hu)).trans (P.grows _),P.grows _,Row.Sc.pow_le_P (hu.trans up) (by decide),?_⟩
  have k : E (Row.maxCost (P (P (P u)))) ≤ jump 6 u := by
    have h1 := Price.budget (P_le_jump 0 u)
    have h2 := Price.budget ((Budget.ground_le_E _).trans h1)
    have h3 := Price.budget ((Budget.ground_le_E _).trans h2)
    exact Price.budget (Price.budget (Price.budget h3))
  have low := (up.trans (P.grows _)).trans ((max_ge _).trans (E.grows _))
  exact (show u+u+E (Row.maxCost (P (P (P u))))+17 ≤
      E (Row.maxCost (P (P (P u))))+E (Row.maxCost (P (P (P u))))+
        E (Row.maxCost (P (P (P u))))+17 from
    Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add low low) _) _).trans
      ((reserve (hu.trans low)).trans ((Budget.ground_le_E _).trans (Price.budget k)))

namespace Rates
variable (a : Rates u r t)
include a

theorem u100 : 100 ≤ u := (by decide : 100 ≤ 2048).trans a.big
theorem r2048 : 2048 ≤ r := a.big.trans ((Nat.le_add_right u (u+7)).trans
  (by rw [←Nat.add_assoc]; exact a.old))
theorem ur : u ≤ r := (Nat.le_add_right u u).trans ((Nat.le_add_right _ 7).trans a.old)

theorem short : u+u+6 ≤ t := (Nat.le_succ _).trans (a.old.trans a.row)
theorem first : u ≤ t := a.ur.trans a.row
theorem bound : E (Row.maxCost t) ≤ jump 7 u :=
  (Nat.le_add_left _ (u+u)).trans ((Nat.le_add_right _ 17).trans a.back)

theorem parameter : ((r:ℝ)^12)⁻¹ ∈ Set.Ioc (0:ℝ) 1 := by
  have hr : (1:ℝ) ≤ r := by exact_mod_cast ((by decide : 1 ≤ 2048).trans a.r2048)
  exact ⟨by positivity,inv_le_one_of_one_le₀ (one_le_pow₀ hr)⟩

theorem precision_inv : (((r:ℝ)^12)⁻¹)⁻¹ ≤ (t:ℝ) := by
  rw [inv_inv]
  exact_mod_cast a.precision

theorem total {B : Finset (RatFunc k)} (card : B.card ≤ P u) :
    (Fintype.card (Index B) : ℝ) * (r:ℝ)⁻¹ ≤ (u:ℝ)⁻¹ := by
  have hp := a.u100
  have hr := a.r2048
  have up : (0:ℝ) < u := Nat.cast_pos.mpr (by omega)
  have rp : (0:ℝ) < r := Nat.cast_pos.mpr (by omega)
  rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ rp up, one_mul]
  exact_mod_cast (count_le hp card).trans a.count

end Rates
#print axioms standard
#print axioms Rates.total
end ConcreteF.Windows.Third
