import ObserveCoords

/-! Coefficient estimates for the explicit interpolation bases. -/
open scoped Classical
noncomputable section
namespace ConcreteF.Windows.Observe.BasisData
set_option maxHeartbeats 650000
variable {k I A : Type*} [Field k] {h : RatFunc k} {w : A → RatFunc k}
    {a b c : k} {L r : ℝ} (v : AbsoluteValue k ℝ)

def small (b : BasisData h w I) (r : ℝ) :=
  ∀ i, v (b.x i) ≤ r ∧ v (b.y i) ≤ r ∧ v (b.z i) ≤ r

theorem plain_two [CharZero k] (ha : a ≠ 0) {u y z : A → k}
    (s : I → k) (hs : Function.Injective s)
    (a1 : v a⁻¹ ≤ L) (hb : v b ≤ L) (hc : v c ≤ L) (a2 : v (2*a)⁻¹ ≤ L)
    (hu : ∀ i, v (u i) ≤ r) (hy : ∀ i, v (y i) ≤ r) (hz : ∀ i, v (z i) ≤ r) :
    small v (plainTwo ha b c u y z s hs) (third L*r) := by
  intro i
  have m := increasing ((v.nonneg _).trans hb)
  have p := (v.nonneg _).trans (hu i)
  exact ⟨(coord_one v (hu i) a1).trans (mul_le_mul_of_nonneg_right (m.1.trans m.2) p),
    (coord_two v (hu i) (hy i) a1 hb a2).trans (mul_le_mul_of_nonneg_right m.2 p),
    coord_three v (hu i) (hy i) (hz i) a1 hb hc a2⟩

theorem plain_one (hb : b ≠ 0) {y z : A → k} (s : I → k) (hs : Function.Injective s)
    (b1 : v b⁻¹ ≤ L) (hc : v c ≤ L)
    (hy : ∀ i, v (y i) ≤ r) (hz : ∀ i, v (z i) ≤ r) :
    small v (plainOne hb c y z s hs) (third L*r) := by
  intro i
  have m := increasing ((v.nonneg _).trans hc)
  have p := (v.nonneg _).trans (hy i)
  exact ⟨(coord_one v (hy i) b1).trans (mul_le_mul_of_nonneg_right (m.1.trans m.2) p),
    (coord_two v (hy i) (hz i) b1 hc b1).trans (mul_le_mul_of_nonneg_right m.2 p),
    (show v 0 ≤ _ by rw [map_zero]; exact mul_nonneg (((v.nonneg _).trans hc).trans (m.1.trans m.2)) p)⟩

theorem star_two (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) {u y z : A → k}
    (s : I → kˣ) (hs : Function.Injective s)
    (a1 : v a⁻¹ ≤ L) (b1 : v b⁻¹ ≤ L) (c1 : v c⁻¹ ≤ L)
    (hu : ∀ i, v (u i) ≤ r) (hy : ∀ i, v (y i) ≤ r) (hz : ∀ i, v (z i) ≤ r) :
    small v (starTwo ha hb hc u y z s hs) (third L*r) := by
  intro i
  have m := increasing ((v.nonneg _).trans a1)
  have p := mul_le_mul_of_nonneg_right (m.1.trans m.2) ((v.nonneg _).trans (hu i))
  exact ⟨(coord_one v (hz i) c1).trans p,(coord_one v (hy i) b1).trans p,
    (coord_one v (hu i) a1).trans p⟩

theorem star_one (hb : b ≠ 0) (hc : c ≠ 0) {y z : A → k} (s : I → kˣ)
    (hs : Function.Injective s) (b1 : v b⁻¹ ≤ L) (c1 : v c⁻¹ ≤ L)
    (hy : ∀ i, v (y i) ≤ r) (hz : ∀ i, v (z i) ≤ r) :
    small v (starOne hb hc y z s hs) (third L*r) := by
  intro i
  have l := (v.nonneg _).trans b1
  have m := increasing l
  have p := (v.nonneg _).trans (hy i)
  have q := mul_le_mul_of_nonneg_right (m.1.trans m.2) p
  exact ⟨(coord_one v (hz i) c1).trans q,(coord_one v (hy i) b1).trans q,
    (show v 0 ≤ _ by rw [map_zero]; exact (mul_nonneg l p).trans q)⟩

#print axioms plain_two
#print axioms star_two
end ConcreteF.Windows.Observe.BasisData
