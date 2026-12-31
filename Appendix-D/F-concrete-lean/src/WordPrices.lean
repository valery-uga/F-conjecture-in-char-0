import WordPlateau

/-!
# Cost and precision of a finite block substitution

For i the smaller alphabet dimension, put q = P(P(i)). Reserve
one drop of at most 1/q across a family of blocks. The estimates
are uniform over the later choice of the starting dimension.
-/
open scoped Classical
open DensityHalesJewett Combinatorics
open ExplicitCurve
noncomputable section
namespace ConcreteF.WordEst
set_option maxHeartbeats 800000
set_option maxRecDepth 3200

variable {A : Size} {x i j q d : ℕ} {ρ : ℝ} {α : Type} [Fintype α]

theorem quadratic_room (hx : 100 ≤ x) (hi : i ≤ x) (hj : j ≤ x) :
    i+i*j ≤ P x := by
  have lim : i+i*j ≤ x+x*x := Nat.add_le_add hi (Nat.mul_le_mul hi hj)
  have t : x ≤ x*x := Nat.le_mul_of_pos_right x (by omega)
  have v : x*x+x*x ≤ 10*x*x := by
    rw [mul_assoc, ← two_mul]
    exact Nat.mul_le_mul_right _ (by decide)
  exact lim.trans (((Nat.add_le_add t le_rfl).trans v).trans (extra hx))

theorem section_room (A : Size) (hx : 100 ≤ x) (ha : Fintype.card α ≤ x)
    (hi : i ≤ x) (hj : j ≤ bank A 14 x) (hq : q ≤ x) :
    sectionCost α (Fin i ⊕ (Fin i × Fin j)) q ≤ bank A 20 x := by
  let K := Fin i ⊕ (Fin i × Fin j)
  have h := (bank A 14).grows x
  have z : Fintype.card K ≤ bank A 16 x := by
    rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    exact (quadratic_room (hx.trans h) (hi.trans h) hj).trans (payP (le_refl _))
  have r := (bank A 16).grows x
  have w := (words_le (hx.trans r) (ha.trans r) z).trans (payP (le_refl (bank A 16 x)))
  have f := (bank A 18).grows x
  have t := z.trans (bank_mono A (by decide : 16 ≤ 18) x)
  exact (Nat.mul_le_mul (Nat.mul_le_mul (hq.trans f) w) t).trans
    ((show (bank A 18 x)*(bank A 18 x)*(bank A 18 x) ≤ P (bank A 18 x) by
      rw [←sq,←pow_succ]
      exact Row.Sc.pow_le_P (hx.trans f) (by decide)).trans (payP (le_refl _)))

theorem tiny (hx : 100 ≤ x) (hi : x ≤ i) :
    (4*(i:ℝ)*(i:ℝ)) * (P i:ℝ)⁻¹ ≤ (x:ℝ)⁻¹/2 := by
  have l : (4*i*i)*(x*2) ≤ P i := by
    calc
      _ ≤ (4*i*i)*(i*2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right 2 hi)
      _ = 8*i^3 := by ring
      _ ≤ i*i^3 := Nat.mul_le_mul_right _ (by omega)
      _ = i^4 := by ring
      _ ≤ P i := Row.Sc.pow_le_P (hx.trans hi) (by decide)
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using half hx l ((hx.trans hi).trans (P.grows _))

theorem separation (hx : 100 ≤ x) (hi : x ≤ i) (ha : Fintype.card α ≤ x)
    (hr : (x:ℝ)⁻¹ ≤ ρ) :
    (P x:ℝ)⁻¹ + (P (P i):ℝ)⁻¹ *
      (1 + 3 * Fintype.card (Line α (Fin i)) / ρ) < ρ := by
  let m := P i
  have ge : x ≤ m := hi.trans (P.grows i)
  have ml : 100 ≤ m := hx.trans ge
  have a : (1:ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have b : (x:ℝ) ≤ m := by exact_mod_cast ge
  have c : (Fintype.card (Line α (Fin i)):ℝ) ≤ m := by
    exact_mod_cast lines_le (hx.trans hi) (ha.trans hi) (Fintype.card_fin i).le
  have ip := inv_pos_of hx
  have h : ρ⁻¹ ≤ x := (inv_anti₀ ip hr).trans_eq (inv_inv _)
  have ma : (1:ℝ) ≤ (m:ℝ)*m := one_le_mul_of_one_le_of_one_le a a
  have bound : 1 + 3 * Fintype.card (Line α (Fin i)) / ρ ≤ 4*(m:ℝ)*m := by
    rw [div_eq_mul_inv]
    have q : 3 * (Fintype.card (Line α (Fin i)):ℝ)*ρ⁻¹ ≤ 3*(m:ℝ)*m :=
      mul_le_mul (mul_le_mul_of_nonneg_left c (by norm_num)) (h.trans b)
        (inv_nonneg.mpr (ip.le.trans hr)) (by positivity)
    linarith only [q,ma]
  have upper := mul_le_mul_of_nonneg_right bound (show 0 ≤ (P m:ℝ)⁻¹ by positivity)
  rw [mul_comm ((P (P i):ℝ)⁻¹)]
  exact (add_le_add (inv_pay hx (le_refl _)) (upper.trans (tiny hx ge))).trans_lt
    (by linarith only [ip,hr])

theorem first_level (A : Size) (x : ℕ) :
    P (P (A (P x))) ≤ bank A 6 x :=
  payP (payP (payA (P_bank A (le_refl 1))))

theorem end_level (A : Size) {s : ℕ} (hs : s ≤ bank A 6 x) :
    up (bank A 20) s ≤ bank A 22 x :=
  payBank (m:=21) (hs.trans (bank_mono A (by decide : 6 ≤ 21) _)) (le_refl _)

#print axioms section_room
#print axioms separation
#print axioms end_level
end ConcreteF.WordEst
