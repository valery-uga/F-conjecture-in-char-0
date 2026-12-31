import StarsScalarCost
import Intervals

/-!
# A level budget for density Hales–Jewett

We use the finite sections, packing and random substitution lemmas
in FullProof (the DensityHalesJewett development by Jan Hubička et al.,
Apache 2.0, with the attribution and license in that file).
The bound below uses a finite descent of extremal densities. It needs
no comparison between an asymptotic infimum and its rate of approach.
-/
open scoped Classical
open DensityHalesJewett Combinatorics
open ExplicitCurve
noncomputable section
namespace ConcreteF.WordEst
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

private opaque protect (A : Size) : {D : Size // D = A} := ⟨A,rfl⟩
def up (A : Size) : Size := (protect (bottom A)).val
theorem up_eq (A : Size) : up A = bottom A := (protect _).property

def bank (A : Size) (n : ℕ) : Size := repeatFn up n A

theorem bank_step (A : Size) (n : ℕ) : bank A (n+1) = up (bank A n) := rfl

theorem bank_eq (A : Size) (n : ℕ) : bank A n = repeatFn bottom.run n A := by
  induction n with
  | zero => rfl
  | succ i ih => rw [bank_step,up_eq,ih]; rfl

theorem bank_mono (A : Size) {n m : ℕ} (h : n ≤ m) : bank A n ≤ bank A m := by
  rw [bank_eq, bank_eq]
  exact repeat_level bottom (srefl A) h

theorem bank_base (A : Size) (n : ℕ) : A ≤ bank A n :=
  bank_mono A (Nat.zero_le _)

theorem pay (A : Size) {m x : ℕ} (h : m ≤ count x) :
    repeatFn A.eval m x ≤ up A x := by
  rw [up_eq]
  exact (repeat_size A A (srefl A) h (Nat.le_refl x)).trans (bottom.pays A x)

theorem pay_twice (A : Size) (x : ℕ) : A (A x) ≤ up A x := pay A (two_le_count x)

theorem P_up (A : Size) (x : ℕ) : P x ≤ up A x := by
  rw [up_eq]
  have m : identity ≤ A := A.grows
  exact (Budget.ground_le_E _).trans ((Budget.E_le_level 0 x).trans (bottom.mono m x))

variable {A : Size} {x z n m : ℕ}

theorem payP (h : z ≤ bank A n x) : P z ≤ bank A (n+2) x :=
  ((P_up (bank A n) z).trans ((up (bank A n)).mono h)).trans
    (((up (bank A n)).mono (bank_mono A (Nat.le_succ n) x)).trans
      (pay_twice (up (bank A n)) x))

theorem payA (h : z ≤ bank A n x) : A z ≤ bank A (n+1) x :=
  ((bank_base A n) z).trans (((bank A n).mono h).trans (pay_twice _ x))

theorem payBank (h : z ≤ bank A n x) (le : m ≤ n) :
    bank A m z ≤ bank A (n+1) x :=
  (bank_mono A le z).trans (((bank A n).mono h).trans (pay_twice _ x))

theorem P_bank (A : Size) {n : ℕ} (hn : 1 ≤ n) : P x ≤ bank A n x :=
  (P_up A x).trans (bank_mono A hn x)

theorem many (hx : 100 ≤ x) : x^2 ≤ count x :=
  (Row.Sc.pow_le_P hx (by decide)).trans ((Budget.ground_le_E _).trans (Nat.le_succ _))

theorem extra (hx : 100 ≤ x) : 10*x*x ≤ P x := by
  have hm := Nat.mul_le_mul_right (x*x) hx
  apply le_trans _ (Row.Sc.pow_le_P hx (by decide : 3 ≤ 125))
  rw [mul_assoc,show x^3 = x*(x*x) by ring]
  exact (Nat.mul_le_mul_right _ (by decide : 10 ≤ 100)).trans hm

theorem twice (hx : 100 ≤ x) : x+x ≤ P x := by
  have h := extra hx
  have k := Nat.mul_le_mul_left (10*x) hx
  omega

theorem upto (h : z ≤ x) (hx : 100 ≤ x) : z+1 ≤ P x :=
  (show z+1 ≤ x+x by omega).trans (twice hx)

theorem cube (hx : 100 ≤ x) : (x+1)^x ≤ P x := by
  have l : x+1 ≤ 2^x := Nat.lt_two_pow_self
  have m := Nat.pow_le_pow_left l x
  rw [←Nat.pow_mul] at m
  have h : x*x ≤ x^20 := by rw [←sq]; exact Nat.pow_le_pow_right (by omega) (by decide)
  exact m.trans ((Nat.pow_le_pow_right (by decide) h).trans
    (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le))

variable {α I : Type} [Fintype α] [Fintype I]

theorem words_le (hx : 100 ≤ x) (ha : Fintype.card α ≤ x) (hi : Fintype.card I ≤ x) :
    Fintype.card (Word α I) ≤ P x := by
  change Fintype.card (I → α) ≤ _
  rw [Fintype.card_fun]
  exact ((Nat.pow_le_pow_left (ha.trans (Nat.le_succ x)) _).trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) hi)).trans (cube hx)

theorem lines_le (hx : 100 ≤ x) (ha : Fintype.card α ≤ x) (hi : Fintype.card I ≤ x) :
    Fintype.card (Line α I) ≤ P x := by
  have m : Fintype.card (Line α I) ≤ Fintype.card (I → Option α) :=
    Fintype.card_le_of_injective Line.idxFun (fun _ _ h => Line.ext h)
  rw [Fintype.card_fun, Fintype.card_option] at m
  exact m.trans ((Nat.pow_le_pow_left (Nat.succ_le_succ ha) _).trans
    ((Nat.pow_le_pow_right (Nat.succ_pos _) hi).trans (cube hx)))

theorem inv_mono {y : ℕ} (hx : 100 ≤ x) (h : x ≤ y) : (y:ℝ)⁻¹ ≤ (x:ℝ)⁻¹ :=
  inv_anti₀ (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr h)

theorem inv_pos_of (hx : 100 ≤ x) : (0:ℝ) < (x:ℝ)⁻¹ :=
  inv_pos.mpr (Nat.cast_pos.mpr (by omega))

theorem inv_pay (hx : 100 ≤ x) (h : P x ≤ z) : (z:ℝ)⁻¹ ≤ (x:ℝ)⁻¹/8 := by
  have l := Nat.mul_le_mul_left (10*x) hx
  have q : 8*x ≤ z := (show 8*x ≤ 10*x*x by omega).trans ((extra hx).trans h)
  have pos : (0:ℝ) < 8*x := by exact_mod_cast (show 0 < 8*x by omega)
  have g : (8:ℝ)*x ≤ z := by exact_mod_cast q
  exact (inv_anti₀ pos g).trans_eq (by rw [mul_inv]; ring)

theorem repeat_forward {X : Type} (f : X → X) (m : ℕ) (x : X) :
    repeatFn f m (f x) = repeatFn f (m+1) x := by
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg f ih

theorem cycle_room (h : m ≤ x) (hx : 100 ≤ x) : 2*m+2 ≤ count x := by
  have l := Nat.mul_le_mul_right x hx
  exact (show 2*m+2 ≤ x^2 by rw [sq]; omega).trans (many hx)

theorem half {l v : ℕ} (hx : 100 ≤ x) (h : l*(x*2) ≤ v) (hv : 100 ≤ v) :
    (l:ℝ)*(v:ℝ)⁻¹ ≤ (x:ℝ)⁻¹/2 := by
  have up : (0:ℝ) < x := Nat.cast_pos.mpr (by omega)
  have vp : (0:ℝ) < v := Nat.cast_pos.mpr (by omega)
  rw [←div_eq_mul_inv,←one_div,div_div,div_le_div_iff₀ vp (by positivity),one_mul]
  exact_mod_cast h

theorem pair_room {l : ℕ} (hx : 100 ≤ x) (g : l ≤ z) (h : x ≤ z) :
    l*(x*2) ≤ P z := by
  have k : l*(x*2) ≤ z*(z*2) := Nat.mul_le_mul g (Nat.mul_le_mul_right 2 h)
  exact k.trans ((show z*(z*2) ≤ 10*z*z by
    rw [show z*(z*2)=2*(z*z) by ring,mul_assoc]
    exact Nat.mul_le_mul_right _ (by decide)).trans (extra (hx.trans h)))

def Bound (α : Type) [Fintype α] [Nonempty α] (A : Size) :=
  ∀ x : ℕ, 100 ≤ x → Fintype.card α ≤ x →
    extremal α (Fin (A x)) ≤ (x:ℝ)⁻¹

#print axioms payP
#print axioms lines_le
#print axioms inv_pay
end ConcreteF.WordEst
