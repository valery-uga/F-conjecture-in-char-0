import ResidualSize
import CRTLatticeChecks

/-!
# Quantitative bounds for requests at the given coefficient field

The pre-request integer q controls the old box and fixes a tolerance
q⁻⁶. The larger integer C is chosen after all lists in the round are
known. This distinction keeps the order of choices explicit.
-/
open scoped Classical NumberField
open NumberField RationalSections ExplicitCurve MeasureTheory
open RationalSections.Localization (placeMap)
open ConcreteF.CRT ConcreteF.CRT.Lattice
open ConcreteF.TriEnergy.Residual.Reservation (Bounded Block Pool PoolBound)
noncomputable section
namespace ConcreteF.TriEnergy.Residual.FixedField
set_option exponentiation.threshold 2048
set_option maxRecDepth 4500
set_option maxHeartbeats 1600000
attribute [local irreducible] ConcreteF.dimD ConcreteF.primeP

abbrev Arc (P : Finset Place) := Block (InfinitePlace Ground) (fun v : ↥P => Lattice.Local v.val)
abbrev Clouds (P : Finset Place) {I : Type} (S : I → Finset Groundˣ) (B : Type) [Fintype B] :=
  Pool (InfinitePlace Ground) (fun v : ↥P => Lattice.Local v.val) (fun i => ↥(S i)) B

variable {q C : ℕ} {t : ℝ}

theorem round_budget (hc : primeP ≤ C) :
    Reservation.drawCost C ≤ E C ∧ Reservation.centerCost C ≤ E C ∧ C^3 ≤ E C := by
  have big := budget100 hc
  have lo : 2 ≤ C := by omega
  have x := Within.start lo (Nat.le_refl C)
  have two := Within.start lo lo
  have frame := ((x.pow (x.add two)).pow x).mul x
  have draw := frame.add frame
  have center := frame.add ((x.add x).mul draw)
  have cube := x.pow (Within.start lo (show 3 ≤ C by omega))
  exact ⟨draw.pay (Nat.le_trans (by decide) big),
    center.pay (Nat.le_trans (by decide) big),cube.pay (Nat.le_trans (by decide) big)⟩

theorem inverse_lower {a b : ℝ} (h : 0 < a) (le : a⁻¹ ≤ b) : b⁻¹ ≤ a :=
  (inv_anti₀ (inv_pos.mpr h) le).trans_eq (inv_inv _)

theorem tolerable (hq : primeP ≤ q) (pt : 0 < t) (tol : t⁻¹ ≤ q) :
    1 ≤ ((q:ℝ)+2)*t ∧ 0 < ((q:ℝ)^3)⁻¹ ∧ ((q:ℝ)^3)⁻¹ < 1/10 ∧
      12*Fintype.card (InfinitePlace Ground)*((q:ℝ)^3)⁻¹ ≤ t := by
  have p := budget_pos hq
  have big := budget_real hq
  have low := inverse_lower pt tol
  have le : 1 ≤ (q:ℝ) := by linarith only [big]
  have sm : 10 < (q:ℝ)^3 :=
    lt_of_lt_of_le (by linarith only [big]) (le_self_pow₀ le (by decide))
  refine ⟨?_,by positivity,?_,?_⟩
  · rw [← div_le_iff₀ pt,one_div]
    linarith only [tol]
  · rw [one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) sm |>
      (fun h => by simpa only [one_div] using h)
  refine le_trans ?_ low
  rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  calc
    _ ≤ (q:ℝ)^2 := by nlinarith only [arch_count_le hq,big]
    _ = _ := by field_simp

theorem arch_request {a b r : ℝ} (hq : primeP ≤ q)
    (ha : a ≤ ((q:ℝ)^6)⁻¹) (hb : b ≤ q) (r0 : 0 < r)
    (hr : r ≤ q) (hi : r⁻¹ ≤ q) (b0 : 0 ≤ b) :
    a*(b+r) ≤ ((q:ℝ)^3)⁻¹*r := by
  have p := budget_pos hq
  have big := budget_real hq
  calc
    _ ≤ ((q:ℝ)^6)⁻¹ * (q+q:ℝ) := mul_le_mul ha (add_le_add hb hr)
      (by positivity) (by positivity)
    _ ≤ ((q:ℝ)^3)⁻¹ * (q:ℝ)⁻¹ := by
      field_simp
      nlinarith only [big]
    _ ≤ _ := mul_le_mul_of_nonneg_left (inverse_lower r0 hi) (by positivity)

theorem finite_request {a b r : ℝ} (hq : primeP ≤ q)
    (ha : a ≤ ((q:ℝ)^6)⁻¹) (hb : b ≤ q) (r0 : 0 < r)
    (hi : r⁻¹ ≤ q) (b0 : 0 ≤ b) : a*b ≤ r := by
  have p := budget_pos hq
  have le : 1 ≤ (q:ℝ) := by linarith only [budget_real hq]
  refine le_trans (mul_le_mul ha hb b0 (by positivity)) ?_
  apply le_trans _ (inverse_lower r0 hi)
  field_simp
  exact one_le_pow₀ le

variable {P : Finset Place} {F : Arc P}

theorem fits_of_bound (hc : primeP ≤ C) (size : Bounded F C) :
    F.Fits (modelMesh P hc) :=
  model_admits hc F.hR F.hS size.ac size.ar size.ai size.fc size.fr size.fi

def nextBox (P : Finset Place) (hc : primeP ≤ C) (active : Set ↥P) : Arc P where
  c := fun _ => 1
  R := (modelMesh P hc).e
  d := fun _ => 1
  S := (modelMesh P hc).paddedRadius active
  hR := (modelMesh P hc).he
  hS := (modelMesh P hc).padded_pos active

theorem next_bounded (hc : primeP ≤ C) (active : Set ↥P) :
    Bounded (nextBox P hc active) (E C) := by
  have one : (1:ℝ) ≤ E C := by linarith only [budget_real (hc.trans (E.grows C))]
  obtain ⟨a,b⟩ := model_padded_bounds hc active
  exact ⟨fun _ => norm_one.le.trans one,fun i => (a i).1.trans one,fun i => (a i).2,
    fun _ => norm_one.le.trans one,fun i => (b i).1.trans one,fun i => (b i).2⟩

theorem next_off (hc : primeP ≤ C) (active : Set ↥P) (v : ↥P) (hv : v ∉ active) :
    (nextBox P hc active).RingAt v :=
  ⟨norm_one.le,if_neg hv⟩

theorem diag_nonzero (P : Finset Place) (a : Groundˣ) (v : ↥P) :
    (diagRing P a.val).2 v ≠ 0 :=
  (map_ne_zero (placeMap (.inr v.val))).mpr a.ne_zero

theorem diag_inverse (P : Finset Place) (a : Groundˣ) (v : ↥P) :
    ((Lattice.principal P a.ne_zero)⁻¹).val.2 v = ((diagRing P a.val).2 v)⁻¹ :=
  map_inv₀ (placeMap (.inr v.val)) _

#print axioms round_budget
#print axioms tolerable
#print axioms next_bounded
end ConcreteF.TriEnergy.Residual.FixedField
