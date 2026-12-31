import CRTLatticeModelCost

/-!
# A common scale for all exponent choices

A grid uses at most B coordinates with exponents at most B+1.
Both the multiplier and its inverse have coordinate norms bounded
by ((B^(B+1))^B). One additional bounded multiplier is allowed in
the comparison of principal translates.
-/
open scoped Classical NumberField
open NumberField ExplicitCurve
open ConcreteF.TriEnergy.Residual.Cyclic
noncomputable section
namespace ConcreteF.CRT.Lattice
set_option exponentiation.threshold 2048
set_option maxRecDepth 3900
set_option maxHeartbeats 1400000
attribute [local irreducible] ConcreteF.dimD ConcreteF.primeP

variable {P : Finset Place} {B N : ℕ} {J : Type} [Fintype J]

def gridCap (B : ℕ) := (B^(B+1))^B

def eta (B : ℕ) := (gridCap B * B) * B^5

theorem Capped.one (P : Finset Place) : Capped (1 : Space P) 1 := by
  constructor
  · intro i
    change ‖(1:ℂ)‖ ≤ 1
    exact norm_one.le
  · intro i
    change ‖(1 : Local i.val)‖ ≤ 1
    exact norm_one.le

theorem Capped.mul {x y : Space P} {a b : ℝ} (u : Capped x a) (v : Capped y b)
    (ha : 0 ≤ a) : Capped (x*y) (a*b) := by
  constructor
  · intro i
    change ‖x.1 i * y.1 i‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (u.1 i) (v.1 i) (norm_nonneg _) ha
  · intro i
    change ‖x.2 i * y.2 i‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (u.2 i) (v.2 i) (norm_nonneg _) ha

theorem Capped.pow {h : Idele P} {b : ℝ} (c : Capped h.val b)
    (hb : 0 ≤ b) (n : ℕ) : Capped (h^n).val (b^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact Capped.one _
  | succ n ih =>
    rw [pow_succ,pow_succ,Units.val_mul]
    exact ih.mul c (pow_nonneg hb _)

omit [Fintype J] in
theorem Capped.prod (s : Finset J) (g : J → Idele P) {b : ℝ}
    (c : ∀ i, Capped (g i).val b) (hb : 0 ≤ b) :
    Capped (∏ i ∈ s, g i).val (b^s.card) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty,Finset.card_empty,pow_zero]; exact Capped.one _
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi,pow_succ',Units.val_mul]
    exact (c i).mul ih hb

theorem grid_cap (ht : primeP ≤ B) (G : J → Idele P) (hj : Fintype.card J ≤ B)
    (hN : N ≤ B) (cost : ∀ i, Capped (G i).val B) (g : Grid J N) :
    Capped (point G g).val (gridCap B) := by
  have b : (1:ℝ) ≤ B := (by norm_num : (1:ℝ) ≤ 100).trans (budget_real ht)
  have c (i : J) : Capped (G i ^ (g i).toAdd.val).val ((B:ℝ)^(B+1)) := by
    have le : (g i).toAdd.val ≤ B+1 := by have := (g i).toAdd.isLt; omega
    exact ((cost i).pow (Nat.cast_nonneg _) _).mono (pow_le_pow_right₀ b le)
  have u := Capped.prod Finset.univ _ c (by positivity)
  rw [Finset.card_univ] at u
  refine u.mono ?_
  rw [gridCap,Nat.cast_pow,Nat.cast_pow]
  exact pow_le_pow_right₀ (one_le_pow₀ b) hj

theorem grid_inv_cap (ht : primeP ≤ B) (G : J → Idele P) (hj : Fintype.card J ≤ B)
    (hN : N ≤ B) (cost : ∀ i, Capped ((G i)⁻¹).val B) (g : Grid J N) :
    Capped ((point G g)⁻¹).val (gridCap B) := by
  have h := grid_cap ht (fun i => (G i)⁻¹) hj hN cost g
  simpa only [point, inv_pow, Finset.prod_inv_distrib] using h

theorem gridCap_pos (ht : primeP ≤ B) : 0 < gridCap B :=
  pow_pos (pow_pos (primeP_prime.pos.trans_le ht) _) _

theorem eta_pos (ht : primeP ≤ B) : 0 < eta B :=
  Nat.mul_pos (Nat.mul_pos (gridCap_pos ht) (primeP_prime.pos.trans_le ht))
    (pow_pos (primeP_prime.pos.trans_le ht) _)

theorem eta_budget (ht : primeP ≤ B) (cap : ∀ v ∈ P, Ideal.absNorm v.asIdeal ≤ B) :
    gridCap B ≤ E B ∧ mesh P (eta B) ≤ E B ∧ denominator P (eta B) ≤ E B := by
  have high := budget100 ht
  have lo := primeP_prime.two_le.trans ht
  have x := Within.start lo (Nat.le_refl B)
  have one := Within.start lo (show 1 ≤ B by omega)
  have five := Within.start lo (show 5 ≤ B by omega)
  have h := (x.pow (x.add one)).pow x
  have e := (h.mul x).mul (x.pow five)
  have m := ((x.factorial.pow (dimWithin ht)).pow e).weaken (mesh_bound cap (eta B))
  have n := (((dimWithin ht).mul m).mul e).add one
  exact ⟨h.pay (Nat.le_trans (by decide) high),m.pay (Nat.le_trans (by decide) high),
    n.pay (Nat.le_trans (by decide) high)⟩

theorem eta_bound (ht : primeP ≤ B) {a b : ℝ} (na : 0 ≤ a)
    (ha : a ≤ (gridCap B * B : ℝ)) (hb : b < (eta B : ℝ)⁻¹) :
    a*b ≤ ((B:ℝ)^5)⁻¹ := by
  have h := Nat.cast_pos (α := ℝ) |>.mpr (gridCap_pos ht)
  have m := budget_pos ht
  refine ((mul_le_mul_of_nonneg_left hb.le na).trans
    (mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ (eta B:ℝ)⁻¹))).trans_eq ?_
  rw [eta,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,mul_inv,←mul_assoc,mul_inv_cancel₀
    (by positivity : (gridCap B * B:ℝ) ≠ 0),one_mul]

#print axioms grid_inv_cap
#print axioms eta_budget
end ConcreteF.CRT.Lattice
