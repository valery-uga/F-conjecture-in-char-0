import MarksBudgetSpan
import Growth

/-!
# The arithmetic for packing a complete depth-d expression set

At depth j, T(d,j) bounds both degrees and absolute values of coordinates.
Since T(d,j+1) = T(d,j)^8 this leaves room for each field operation.
Clearing the denominators of the entire set still stays below P(d).
-/

namespace ConcreteF.Budget

def T (d j : ℕ) : ℕ := 2^(2^(d^4+3*j))

theorem T_succ (d j : ℕ) : T d (j+1) = (T d j)^8 := by
  unfold T
  rw [show d^4 + 3*(j+1) = (d^4+3*j)+3 by omega, pow_add 2 (d^4+3*j), pow_mul]
  rfl

theorem T_ge {d : ℕ} (hd : 100 ≤ d) (j : ℕ) : 6 ≤ T d j := by
  have a : d ≤ d^4 := Nat.le_self_pow (by decide) _
  have b : 2 ≤ d^4 + 3*j := by omega
  exact (show 6 ≤ 2^(2^2) by decide).trans
    (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) b))

theorem mult_le_T {D d : ℕ} (hD : D ≤ 2*d) (hd : 100 ≤ d) (j : ℕ) :
    multiplier D ≤ T d j := by
  have h₀ : D ≤ 2^D := Nat.lt_two_pow_self.le
  have h₁ : d ≤ d^2 := Nat.le_self_pow (by decide) _
  have h₂ : D + (D+D)*D ≤ d^4 := by
    calc
      _ ≤ 2*d + (2*d+2*d)*(2*d) := Nat.add_le_add hD
        (Nat.mul_le_mul (Nat.add_le_add hD hD) hD)
      _ = 2*d + 8*d^2 := by ring
      _ ≤ 10*d^2 := by omega
      _ ≤ d^2*d^2 := Nat.mul_le_mul_right _ (by omega)
      _ = d^4 := by ring
  have h₃ : D + (D+D)*D ≤ 2^(d^4+3*j) :=
    (h₂.trans (Nat.le_add_right _ _)).trans Nat.lt_two_pow_self.le
  calc
    _ ≤ 2^D * (2^D*2^D)^D := Nat.mul_le_mul h₀
      (Nat.pow_le_pow_left (Nat.mul_le_mul h₀ h₀) _)
    _ = 2^(D+(D+D)*D) := by rw [pow_add 2 D ((D+D)*D), pow_mul, pow_add]
    _ ≤ T d j := Nat.pow_le_pow_right (by decide) h₃

theorem card_le_T {K : Type*} [Field K] (w : K) {d : ℕ} (hd : 100 ≤ d) :
    (opSet w d).card ≤ T d d := by
  unfold T
  apply (opSet_card w d).trans
  exact Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_right (by decide) (by omega))

theorem product_le_P {d : ℕ} (hd : 100 ≤ d) :
    ((T d d)^5)^(T d d) ≤ ExplicitCurve.P d := by
  let u := 2^(d^4+3*d)
  have uT : u ≤ T d d := Nat.lt_two_pow_self.le
  have hu : 3 ≤ u := by
    apply (show 3 ≤ d^4+3*d by omega).trans
    exact Nat.lt_two_pow_self.le
  have e : d^4 + 3*d + 2 ≤ d^20 := by
    have hd' : d ≤ d^4 := Nat.le_self_pow (by decide) _
    calc
      _ ≤ 6*d^4 := by omega
      _ ≤ d*d^4 := Nat.mul_le_mul_right _ (by omega)
      _ = d^5 := by ring
      _ ≤ d^20 := Nat.pow_le_pow_right (by omega) (by decide)
  have h₁ : 3+(u+u) ≤ 2^(d^20) := by
    calc
      _ ≤ u*4 := by omega
      _ = 2^(d^4 + 3*d + 2) := by rw [pow_add 2 (d^4+3*d) 2]; rfl
      _ ≤ _ := Nat.pow_le_pow_right (by decide) e
  have h₂ : (u*5) * T d d ≤ 2^(2^(d^20)) := by
    calc
      _ ≤ (T d d*8) * T d d := Nat.mul_le_mul_right _ (Nat.mul_le_mul uT (by decide))
      _ = 2^3 * (2^u * 2^u) := by
        change (2^u*8)*2^u = _
        ring
      _ = 2^(3+(u+u)) := by rw [← pow_add,← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) h₁
  change ((2^u)^5)^(T d d) ≤ 2^(2^(2^(d^20)))
  rw [← pow_mul,← pow_mul,← Nat.mul_assoc]
  exact Nat.pow_le_pow_right (by decide) h₂

theorem degree_le_P {d : ℕ} (hd : 100 ≤ d) :
    T d d * T d d ≤ ExplicitCurve.P d := by
  have h := T_ge hd d
  apply le_trans _ (product_le_P hd)
  rw [← sq,← pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by omega)

#print axioms mult_le_T
#print axioms product_le_P
#print axioms degree_le_P
end ConcreteF.Budget
