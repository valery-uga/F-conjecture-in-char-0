import ChartNetJoint
import ChartNetSize

/-!
# The extra depth and size of the two nets on the prescribed field

For a list with bounded expression depth, one and the same extra depth
works at every finite place. We also give bounds for the number of
entries and for their lift depth when the sizes of the finite place list,
the residue fields and the desired precisions have already been bounded.
-/

open scoped NumberField Classical
open NumberField
open RationalSections.Localization (PrimeOf)
open ConcreteF.CRT ConcreteF.Final
open ExplicitCurve (P)
noncomputable section
namespace ConcreteF.SecondChart

theorem extra_le_scalar {d : ℕ} (ht : primeP ≤ d)
    {B : Finset (Pt Ground)} (short : ∀ r ∈ B, Bdd omegaK d r)
    (v : PrimeOf Ground) : extra v B ≤ scalarBound d := by
  apply Finset.sup_le
  intro r hr
  exact Nat.ceil_le.mpr (max_le (ground_finite ht (short r hr).1 v)
    (ground_finite ht (short r hr).2 v))

theorem extra_le_P {d : ℕ} (ht : primeP ≤ d)
    {B : Finset (Pt Ground)} (short : ∀ r ∈ B, Bdd omegaK d r)
    (v : PrimeOf Ground) : extra v B ≤ P d :=
  (extra_le_scalar ht short v).trans (scalarBound_le_P ht)

theorem ring_size {k : Type*} [Field k] [NumberField k] (v : PrimeOf k) (n : ℕ) :
    Fintype.card (R v n) = Ideal.absNorm v.asIdeal ^ n := by
  rw [← Nat.card_eq_fintype_card,← map_pow,Ideal.absNorm_apply]
  rfl

theorem residue_size {k : Type*} [Field k] [NumberField k] (v : PrimeOf k) :
    Fintype.card (res v) = Ideal.absNorm v.asIdeal := by
  rw [← Nat.card_eq_fintype_card,Ideal.absNorm_apply]
  rfl

private theorem net_big {u : ℕ} (hu : 100 ≤ u) :
    (u^(2*u))^u + 6*u + 1 ≤ P u := by
  have h0 : 0 < u := by omega
  have powbound : (u^(2*u))^u ≤ (2:ℕ)^(2*u^3) := by
    calc
      _ ≤ ((2^u)^(2*u))^u := Nat.pow_le_pow_left
          (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _) _
      _ = _ := by rw [←pow_mul,←pow_mul]; congr 1; ring
  have h₂ := Nat.le_self_pow (by decide : 2 ≠ 0) u
  have h₃ : 100*u ≤ u^3 := by
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ (hu.trans h₂)
  have h₄ : 2*u^3+1 ≤ u^4 := by
    have hy := Nat.mul_le_mul_right (u^3) hu
    rw [pow_succ u 3,Nat.mul_comm (u^3)]
    omega
  have lo : 6*u+1 ≤ 2^(2*u^3) :=
    Nat.le_trans (show 6*u+1 ≤ 2*u^3 by omega) Nat.lt_two_pow_self.le
  have t := Budget.T_ge hu u
  calc
    _ ≤ 2^(2*u^3)+2^(2*u^3) := by omega
    _ = 2^(2*u^3+1) := by rw [pow_succ]; omega
    _ ≤ Budget.T u u := Nat.pow_le_pow_right (by decide)
      ((h₄.trans (Nat.le_add_right _ (3*u))).trans Nat.lt_two_pow_self.le)
    _ ≤ Budget.T u u * Budget.T u u := Nat.le_mul_of_pos_left _ (by omega)
    _ ≤ P u := Budget.degree_le_P hu

section
variable {k V : Type*} [Field k] [NumberField k] [Fintype V]
    {u p : ℕ} {π : V → PrimeOf k} {m : V → ℕ}
    (hu : 100 ≤ u) (hv : Fintype.card V ≤ u)
    (hq : ∀ v, Ideal.absNorm (π v).asIdeal ≤ u) (hm : ∀ v, m v ≤ 2*u)

include hu hv hq hm

theorem lift_le_P (hp : p ≤ u) : liftDepth (3*p) (modulus π m) ≤ P u := by
  have h0 : 0 < u := by omega
  have a : modulus π m ≤ (u^(2*u))^u := by
    calc
      _ ≤ ∏ v, Fintype.card (res (π v)) ^ m v := modulus_bound _ _
      _ ≤ ∏ _v : V, u^(2*u) := by
        refine Finset.prod_le_prod' fun v _ => ?_
        rw [residue_size]
        exact (Nat.pow_le_pow_left (hq v) _).trans (Nat.pow_le_pow_right h0 (hm v))
      _ = (u^(2*u))^(Fintype.card V) := by rw [Finset.prod_const,Finset.card_univ]
      _ ≤ _ := Nat.pow_le_pow_right (pow_pos h0 _) hv
  apply le_trans _ (net_big hu)
  unfold liftDepth
  omega

private theorem slot_sum (j : ℕ) (hj : j ≤ 4) :
    (∑ v, Fintype.card (R (π v) (m v)) ^ j) ≤ P u := by
  have h0 : 0 < u := by omega
  have hh : 0 < u^(2*u) := pow_pos h0 _
  calc
    _ ≤ ∑ _v : V, (u^(2*u))^4 := by
      apply Finset.sum_le_sum
      intro v _
      rw [ring_size]
      have uq := (Nat.pow_le_pow_left (hq v) (m v)).trans (Nat.pow_le_pow_right h0 (hm v))
      exact (Nat.pow_le_pow_left uq _).trans (Nat.pow_le_pow_right hh hj)
    _ = Fintype.card V * (u^(2*u))^4 := by rw [Finset.sum_const,Finset.card_univ,smul_eq_mul]
    _ ≤ (u^(2*u))^5 := by
      rw [show (u^(2*u))^5 = (u^(2*u)) * (u^(2*u))^4 by ring]
      exact Nat.mul_le_mul_right _ (hv.trans (Nat.le_self_pow (by omega) _))
    _ ≤ (u^(2*u))^u := Nat.pow_le_pow_right hh (by omega)
    _ ≤ P u := Nat.le_trans (by omega) (net_big hu)

theorem slot_sizes :
    Fintype.card (DSlots π m) ≤ P u ∧ Fintype.card (ASlots π m) ≤ P u :=
  ⟨(dSlots_count _ _).trans (slot_sum hu hv hq hm 2 (by decide)),
    (aSlots_count _ _).trans (slot_sum hu hv hq hm 4 (by decide))⟩

end

variable {V : Type*} [Fintype V] {d : ℕ}
    {π : V → PrimeOf Ground} {m : V → ℕ} {B : Finset (Pt Ground)}

/-- If the desired depth, place count, residue sizes and input coordinates
are bounded by d, then two applications of P suffice, including the
extra depth at every finite place. -/
theorem net_budget (ht : primeP ≤ d) (hv : Fintype.card V ≤ d)
    (hq : ∀ v, Ideal.absNorm (π v).asIdeal ≤ d) (hm : ∀ v, m v ≤ d)
    (short : ∀ r ∈ B, Bdd omegaK d r) :
    let depth := fun v => m v + extra (π v) B
    liftDepth (3*primeP) (modulus π depth) ≤ P (P d) ∧
    Fintype.card (DSlots π depth) ≤ P (P d) ∧
    Fintype.card (ASlots π depth) ≤ P (P d) := by
  have u := P.grows d
  have hc : primeP ≤ P d := ht.trans u
  have lo : 100 ≤ P d :=
    (show 100 ≤ 2^816 by decide +kernel).trans (primeP_large.le.trans hc)
  have hs : ∀ v, m v + extra (π v) B ≤ 2*P d := by
    intro v
    rw [two_mul]
    exact Nat.add_le_add ((hm v).trans u) (extra_le_P ht short (π v))
  have q := fun v => (hq v).trans u
  exact ⟨lift_le_P lo (hv.trans u) q hs hc,slot_sizes lo (hv.trans u) q hs⟩

#print axioms extra_le_P
#print axioms ring_size
#print axioms net_budget
end ConcreteF.SecondChart
