import ChartNetDepth
import Depth

/-!
# Budget for an actual stage of the two nets

The lifts are chosen from the power basis modulo a common integer.
Every operation here is accounted for before consulting any coloring.
-/
open scoped Classical NumberField
open NumberField
open RationalSections.Localization (PrimeOf)
open ConcreteF.Final ConcreteF.CRT
open ExplicitCurve (P)
noncomputable section
namespace ConcreteF.SecondChart

theorem plus_nine {d : ℕ} (h : 100 ≤ d) : d+9 ≤ P d := by
  have a : 100*d ≤ d^2 := by rw [sq]; exact Nat.mul_le_mul_right _ h
  have k : d+9 ≤ d^20 :=
    (show d+9 ≤ d^2 by omega).trans (Nat.pow_le_pow_right (by omega) (by decide))
  exact k.trans (Nat.lt_two_pow_self.le.trans
    (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le))

set_option exponentiation.threshold 8192 in
theorem net_bound_succ {x : ℕ} {i : ℕ} (h : x ≤ depth i) : P x ≤ depth (i+1) :=
  (P.mono h).trans ((Budget.ground_le_E _).trans (growBudget i (2^4096)))

theorem operation_room {d : ℕ} (h : 100 ≤ d) (u : d ≤ depth 999993) :
    P (P d) + 9 ≤ actionDepth := by
  have f := h.trans ((P.grows d).trans (P.grows _))
  have e := net_bound_succ (net_bound_succ (net_bound_succ u))
  exact (plus_nine f).trans (e.trans (budgetAt_le (by decide : 999993+1+1+1 ≤ 999997)))

variable {V : Type*} [Fintype V] {d : ℕ} (π : V → PrimeOf Ground)
  (b s : V → ℕ) (B : Finset (Pt Ground))

def enlarged : V → ℕ := fun v => s v + extra (π v) B

omit [Fintype V] in
theorem enlarged_ne (hs : ∀ v, 0 < s v) (v : V) :
    NeZero (enlarged π s B v) := ⟨(Nat.add_pos_left (hs v) _).ne'⟩

structure Inputs (d : ℕ) : Prop where
  prime : primeP ≤ d
  work : d ≤ depth 999993
  count : Fintype.card V ≤ d
  residue : ∀ v, Ideal.absNorm (π v).asIdeal ≤ d
  first : ∀ v, 0 < b v ∧ b v ≤ d
  second : ∀ v, 0 < s v ∧ s v ≤ d
  old : ∀ p ∈ B, Bdd omegaK d p

variable {π b s B}

theorem Inputs.large (h : Inputs π b s B d) : 100 ≤ d :=
  (show 100 ≤ 2^816 by decide +kernel).trans (primeP_large.le.trans h.prime)

theorem Inputs.first_bound (h : Inputs π b s B d) :
    liftDepth (3*primeP) (modulus π b) ≤ P (P d) := by
  have lim := lift_le_P h.large h.count h.residue
    (m := b) (fun v => (h.first v).2.trans (by omega)) h.prime
  exact lim.trans (P.grows _)

theorem Inputs.second_bound (h : Inputs π b s B d) :
    liftDepth (3*primeP) (modulus π (enlarged π s B)) ≤ P (P d) :=
  (net_budget h.prime h.count h.residue (m := s) (fun v => (h.second v).2) h.old).1

theorem Inputs.card (h : Inputs π b s B d) :
    Fintype.card (DSlots π b) ≤ P d ∧
    Fintype.card (ASlots π (enlarged π s B)) ≤ P (P d) :=
  ⟨(slot_sizes h.large h.count h.residue (m := b)
      (fun v => (h.first v).2.trans (by omega))).1,
    (net_budget h.prime h.count h.residue (m := s) (fun v => (h.second v).2) h.old).2.2⟩

#print axioms operation_room
#print axioms Inputs.first_bound
#print axioms Inputs.second_bound
#print axioms Inputs.card
end ConcreteF.SecondChart
