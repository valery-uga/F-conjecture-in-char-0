import ChartNetRed

/-!
# The two relative actions are small in the absolute value at P

The plane estimate accounts for the possible denominators of every
earlier certificate point. The same representative works for the full
finite set of points, and the bound depends on their maximum size.
-/

open NumberField
open scoped Classical NumberField
open RationalSections.Localization (PrimeOf placeNorm)
open ConcreteF.Final
noncomputable section
namespace ConcreteF

namespace CRT
variable {k : Type*} [Field k] [NumberField k] {P : PrimeOf k} {m : ℕ} [NeZero m]
    {L : QuotientLift (𝓞 k) k (R P m)}

theorem reduces_unit_norm (he : L.emb = algebraMap (𝓞 k) k)
    (hr : L.red = red P m) {x : k} {r : R P m} (hx : L.Reduces x r) (hu : IsUnit r) :
    placeNorm (.inr P) x = 1 := by
  have hi := reduces_bounded he hr (hx.inv hu)
  have h := reduces_bounded he hr hx
  have eq : placeNorm (.inr P) x * placeNorm (.inr P) x⁻¹ = 1 := by
    rw [← map_mul,mul_inv_cancel₀ (hx.ne_zero hu.ne_zero),map_one]
  refine h.antisymm ?_
  simpa only [mul_one,eq] using
    (mul_le_mul_of_nonneg_left hi ((placeNorm (.inr P)).nonneg x))

end CRT

namespace SecondChart
open ConcreteF.CRT
variable {k : Type*} [Field k] [NumberField k] {P : PrimeOf k}
    {x y z : Pt k} {s j m : ℕ}

def room (P : PrimeOf k) (j : ℕ) (r : Pt k) : Prop :=
  placeNorm (.inr P) r.1 ≤ (Ideal.absNorm P.asIdeal : ℝ)^j ∧
    placeNorm (.inr P) r.2 ≤ (Ideal.absNorm P.asIdeal : ℝ)^j

/-- A common additional depth sufficient for all points of B. -/
def extra (P : PrimeOf k) (B : Finset (Pt k)) : ℕ :=
  B.sup (fun r => ⌈max (placeNorm (.inr P) r.1) (placeNorm (.inr P) r.2)⌉₊)

theorem room_extra {B : Finset (Pt k)} {r : Pt k} (hr : r ∈ B) :
    room P (extra P B) r := by
  let n := extra P B
  have ht : ⌈max (placeNorm (.inr P) r.1) (placeNorm (.inr P) r.2)⌉₊ ≤ n :=
    Finset.le_sup (f := fun r : Pt k =>
      ⌈max (placeNorm (.inr P) r.1) (placeNorm (.inr P) r.2)⌉₊) hr
  have hq : 2 ≤ Ideal.absNorm P.asIdeal :=
    NumberField.HeightOneSpectrum.one_lt_absNorm P
  have lt : (n : ℝ) ≤ (Ideal.absNorm P.asIdeal : ℝ)^n := by
    exact_mod_cast Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hq n)
  exact max_le_iff.mp ((Nat.le_ceil _).trans
    ((Nat.cast_le.mpr ht).trans lt))

private theorem add_bound {u v : k} {b : ℝ}
    (hu : placeNorm (.inr P) u ≤ b) (hv : placeNorm (.inr P) v ≤ b) :
    placeNorm (.inr P) (u+v) ≤ b :=
  (NumberField.HeightOneSpectrum.adicAbv_add_le_max k P u v).trans (max_le hu hv)

theorem width_shrink (P : PrimeOf k) (le : s+j ≤ m) :
    width P m * (Ideal.absNorm P.asIdeal : ℝ)^j ≤ width P s := by
  have hq : 1 ≤ (Ideal.absNorm P.asIdeal : ℝ) := by
    exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm P).le
  have pos : 0 < (Ideal.absNorm P.asIdeal : ℝ) := zero_lt_one.trans_le hq
  change ((Ideal.absNorm P.asIdeal : ℝ)^m)⁻¹ * (Ideal.absNorm P.asIdeal : ℝ)^j ≤ _
  apply le_trans (mul_le_mul_of_nonneg_right
    (inv_anti₀ (pow_pos pos _) (pow_le_pow_right₀ hq le)) (pow_pos pos j).le)
  exact le_of_eq (by unfold width; rw [pow_add,mul_inv, mul_assoc,inv_mul_cancel₀
    (pow_ne_zero j pos.ne'),mul_one])

theorem width_mono (P : PrimeOf k) (le : s ≤ m) : width P m ≤ width P s := by
  simpa only [pow_zero,mul_one] using width_shrink (j := 0) P le

private theorem product_bound {a u : k}
    (hs : placeNorm (.inr P) a ≤ width P m)
    (hu : placeNorm (.inr P) u ≤ (Ideal.absNorm P.asIdeal : ℝ)^j) (le : s+j ≤ m) :
    placeNorm (.inr P) (a*u) ≤ width P s := by
  rw [map_mul]
  exact (mul_le_mul hs hu ((placeNorm (.inr P)).nonneg u) (width_pos P m).le).trans
    (width_shrink P le)

variable [NeZero m] {L : QuotientLift (𝓞 k) k (R P m)}
    (he : L.emb = algebraMap (𝓞 k) k) (hr : L.red = red P m)
include he hr

theorem DMatches.close {i : DIndex (R P m)}
    (q : DMatches L x y z i) (h : Good x y z) :
    closePt P m (dPoint h (dData L i)) (1,0) :=
  ⟨reduces_close he hr (q.reduces h).1 L.reduces_one,
    reduces_close he hr (q.reduces h).2 L.reduces_zero⟩

theorem DMatches.bounded {i : DIndex (R P m)}
    (q : DMatches L x y z i) (h : Good x y z) :
    boundedPt P (dPoint h (dData L i)) :=
  ⟨reduces_bounded he hr (q.reduces h).1, reduces_bounded he hr (q.reduces h).2⟩

theorem AMatches.close {i : AIndex (R P m)}
    (q : AMatches L y z i) (h : Good x y z) {r : Pt k}
    (a : room P j r) (le : s+j ≤ m) :
    closePt P s (aPoint h (aData L i) r) r := by
  let p := aData L i
  let α := (p.1.1-y.1)/ell y z
  let β := (p.1.2-y.2+shift y z*(p.1.1-y.1))/ell y z
  let γ := p.2.1/ell y z
  let δ := γ*(shift y z-p.2.2)
  obtain ⟨f,g,t,u⟩ := q.reduces
  have ha : placeNorm (.inr P) α ≤ width P m := reduces_small he hr f
  have hb : placeNorm (.inr P) β ≤ width P m := reduces_small he hr g
  have hg : placeNorm (.inr P) (γ-1) ≤ width P m := reduces_small he hr t
  have hd : placeNorm (.inr P) δ ≤ width P m := reduces_small he hr u
  have ws := width_mono P (show s ≤ m by omega)
  constructor
  · change placeNorm (.inr P) (α + γ*r.1-r.1) ≤ _
    rw [show α+γ*r.1-r.1 = α+(γ-1)*r.1 by ring]
    exact add_bound (ha.trans ws) (product_bound hg a.1 le)
  · change placeNorm (.inr P) (β+δ*r.1+γ*r.2-r.2) ≤ _
    rw [show β+δ*r.1+γ*r.2-r.2 = β+δ*r.1+(γ-1)*r.2 by ring]
    exact add_bound (add_bound (hb.trans ws) (product_bound hd a.1 le)) (product_bound hg a.2 le)

end SecondChart

#print axioms CRT.reduces_unit_norm
#print axioms SecondChart.room_extra
#print axioms SecondChart.width_shrink
#print axioms SecondChart.DMatches.close
#print axioms SecondChart.AMatches.close
end ConcreteF
