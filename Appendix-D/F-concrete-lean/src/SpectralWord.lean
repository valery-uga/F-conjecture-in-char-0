import SpectralGround
import VecTreeLengths

/-!
# Error propagation along the actual power words of Note F

The bounds are expressed by a required inverse precision on the input
generators. Power words use independent exponent lists, and both signs
occur. The formulas do not depend on the random draw.
-/
open scoped Classical BigOperators
open ConcreteF.TriEnergy.Tree ConcreteF.TriEnergy.Signed
open RationalSections.Localization (PrimeOf AllPlaces placeNorm)
noncomputable section
namespace ConcreteF.TriEnergy.Spectral

variable {k : Type*} [Field k] {p : AbsoluteValue k ℝ} {n m : ℕ}

structure Near (p : AbsoluteValue k ℝ) (n : ℕ) (a b : kˣ) : Prop where
  fwd : p ((a:k)/(b:k)-1) ≤ (n:ℝ)⁻¹
  back : p ((b:k)/(a:k)-1) ≤ (n:ℝ)⁻¹

namespace Near
variable {a b c d : kˣ}

theorem self (p : AbsoluteValue k ℝ) (n : ℕ) (a : kˣ) : Near p n a a := by
  constructor <;> simp

theorem relax (h : Near p m a b) (hn : 0 < n) (le : n ≤ m) : Near p n a b := by
  have t := inv_anti₀ (Nat.cast_pos.mpr hn : (0:ℝ) < n) (Nat.cast_le.mpr le)
  exact ⟨h.fwd.trans t,h.back.trans t⟩

theorem inv (h : Near p n a b) : Near p n a⁻¹ b⁻¹ := by
  constructor
  · rw [Units.val_inv_eq_inv_val,Units.val_inv_eq_inv_val,inv_div_inv]
    exact h.back
  rw [Units.val_inv_eq_inv_val,Units.val_inv_eq_inv_val,inv_div_inv]
  exact h.fwd

theorem mul (h : Near p (3*n) a b) (g : Near p (3*n) c d) (hn : 0 < n) :
    Near p n (a*c) (b*d) := by
  have plus : ((↑(3*n) : ℝ)⁻¹) ≤ 1 :=
    inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (Nat.mul_pos (by decide) hn))
  have npos : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have arithmetic : 2*(↑(3*n):ℝ)⁻¹ + (↑(3*n):ℝ)⁻¹ = (n:ℝ)⁻¹ := by
    push_cast
    field_simp
    ring
  constructor
  · rw [Units.val_mul,Units.val_mul,← div_mul_div_comm]
    exact (times_close p h.fwd g.fwd plus).trans_eq arithmetic
  rw [Units.val_mul,Units.val_mul,← div_mul_div_comm]
  exact (times_close p h.back g.back plus).trans_eq arithmetic

end Near

def prodNeed (m n : ℕ) := 100*(m+1)*n

theorem prodNeed_pos (m : ℕ) (hn : 0 < n) : 0 < prodNeed m n :=
  Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) hn

theorem prodNeed_ge (m n : ℕ) : n ≤ prodNeed m n :=
  Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) (Nat.succ_pos m))

theorem near_product {I : Type*} (V : Finset I) (x y : I → kˣ)
    (hm : V.card ≤ m) (hn : 0 < n)
    (h : ∀ j ∈ V, Near p (prodNeed m n) (x j) (y j)) :
    Near p n (∏ j ∈ V, x j) (∏ j ∈ V, y j) := by
  have le : V.card ≤ m+1 := by omega
  constructor
  · rw [unit_prod,unit_prod,← one_div]
    apply prod_relative _ _ _ _ le hn
    intro i hi
    simpa only [prodNeed,Nat.cast_mul,Nat.cast_ofNat,one_div] using (h i hi).fwd
  rw [unit_prod,unit_prod,← one_div]
  apply prod_relative _ _ _ _ le hn
  intro i hi
  simpa only [prodNeed,Nat.cast_mul,Nat.cast_ofNat,one_div] using (h i hi).back

theorem Near.pow {a b : kˣ} (h : Near p (prodNeed m n) a b) (hn : 0 < n)
    (l : ℕ) (hl : l ≤ m) : Near p n (a^l) (b^l) := by
  have L := near_product (Finset.range l) (fun _ => a) (fun _ => b)
    (m := m) (by simpa using hl) hn (fun _ _ => h)
  simpa only [Finset.prod_const,Finset.card_range] using L

variable {U : Type*} [Fintype U] {L : ℕ → ℕ} {g h : U → kˣ}

def powerNeed (U : Type*) [Fintype U] (m n : ℕ) :=
  prodNeed m (prodNeed (Fintype.card U) n)

theorem near_powerWord (hn : 0 < n)
    (e : ∀ v, Near p (powerNeed U m n) (g v) (h v)) (a : U → Fin m) :
    Near p n (powerWord g m a) (powerWord h m a) :=
  near_product Finset.univ _ _ (Finset.card_univ.le) hn fun v _ =>
    (e v).pow (prodNeed_pos _ hn) _ (a v).isLt.le

def ampNeed (U : Type*) [Fintype U] (L : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, n => n
  | j+1, n => max (powerNeed U (L j) (3*(3*n))) (ampNeed U L j (3*n))

theorem ampNeed_ge (U : Type*) [Fintype U] (L : ℕ → ℕ) (j n : ℕ) :
    n ≤ ampNeed U L j n := by
  induction j generalizing n with
  | zero => exact Nat.le_refl _
  | succ j ih =>
    rw [ampNeed]
    exact (Nat.le_trans (show n ≤ 3*n by omega) (ih _)).trans (le_max_right _ _)

theorem near_ampWord (j : ℕ) (hn : 0 < n)
    (e : ∀ v, Near p (ampNeed U L j n) (g v) (h v)) (a : Amp U L j) :
    Near p n (ampWord g L j a) (ampWord h L j a) := by
  induction j generalizing n with
  | zero => exact Near.self _ _ _
  | succ j ih =>
    have n3 : 0 < 3*n := by omega
    have n9 : 0 < 3*(3*n) := by omega
    have e1 (v) : Near p (powerNeed U (L j) (3*(3*n))) (g v) (h v) :=
      (e v).relax (prodNeed_pos _ (prodNeed_pos _ n9)) (by rw [ampNeed]; exact le_max_left _ _)
    have e2 (v) : Near p (ampNeed U L j (3*n)) (g v) (h v) :=
      (e v).relax (n3.trans_le (ampNeed_ge _ _ _ _)) (by rw [ampNeed]; exact le_max_right _ _)
    let z : ((U → Fin (L j)) × (U → Fin (L j))) × Amp U L j := a
    exact Near.mul ((near_powerWord n9 e1 z.1.1).inv.mul (near_powerWord n9 e1 z.1.2) n3)
      (ih n3 e2 z.2) hn

#print axioms near_product
#print axioms near_ampWord
end ConcreteF.TriEnergy.Spectral
