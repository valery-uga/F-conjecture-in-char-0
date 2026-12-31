import ObserveCost

/-! A single upper bound for all four formulas for direction coordinates. -/
open scoped Classical
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 700000
variable {k : Type*} [Field k] (v : AbsoluteValue k ℝ) {L r : ℝ}
    {a b c d u w z : k}

def second (L : ℝ) := (1+L*L)*L
def third (L : ℝ) := (1+L*L+second L*L)*L

theorem increasing (hL : 0 ≤ L) : L ≤ second L ∧ second L ≤ third L := by
  constructor
  · unfold second
    exact le_mul_of_one_le_left hL (by nlinarith)
  unfold third second
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hL

theorem coord_one (hu : v u ≤ r) (ha : v a⁻¹ ≤ L) :
    v (u/a) ≤ L*r := by
  rw [div_eq_mul_inv,mul_comm,map_mul]
  exact mul_le_mul ha hu (v.nonneg _) ((v.nonneg _).trans ha)

theorem coord_two (hu : v u ≤ r) (hw : v w ≤ r) (ha : v a⁻¹ ≤ L)
    (hb : v b ≤ L) (hd : v d⁻¹ ≤ L) :
    v ((w-u/a*b)/d) ≤ second L*r := by
  have hl := (v.nonneg _).trans hb
  have hr := (v.nonneg _).trans hu
  rw [div_eq_mul_inv _ d,map_mul]
  refine (mul_le_mul ((map_sub_le_add v _ _).trans
    (add_le_add hw (show v (u/a*b) ≤ L*r*L by
      rw [map_mul]; exact mul_le_mul (coord_one v hu ha) hb (v.nonneg _) (by positivity))))
    hd (v.nonneg _) (by positivity)).trans_eq ?_
  unfold second
  ring

theorem coord_three (hu : v u ≤ r) (hw : v w ≤ r) (hz : v z ≤ r)
    (ha : v a⁻¹ ≤ L) (hb : v b ≤ L) (hc : v c ≤ L) (hd : v d⁻¹ ≤ L) :
    v ((z-u/a*c-(w-u/a*b)/d*b)/a) ≤ third L*r := by
  have hl := (v.nonneg _).trans hb
  have hr := (v.nonneg _).trans hu
  have left : v (u/a*c) ≤ L*r*L := by
    rw [map_mul]; exact mul_le_mul (coord_one v hu ha) hc (v.nonneg _) (by positivity)
  have right : v ((w-u/a*b)/d*b) ≤ second L*r*L := by
    rw [map_mul]
    exact mul_le_mul (coord_two v hu hw ha hb hd) hb (v.nonneg _) (by unfold second; positivity)
  rw [div_eq_mul_inv _ a,map_mul]
  have m := (map_sub_le_add v _ _).trans (add_le_add
    ((map_sub_le_add v _ _).trans (add_le_add hz left)) right)
  refine (mul_le_mul m ha (v.nonneg _) ((v.nonneg _).trans m)).trans_eq ?_
  unfold third
  ring

#print axioms coord_three
end ConcreteF.Windows.Observe
