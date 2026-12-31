import FRAvg

/-!
# Moments of the signed sum on the Boolean cube

The law is uniform on the entire function type. Each induction step
uses the bijection reversing one sign, leaving all other coordinates
unchanged. The fourth moment is exact and still records the largest
single-coordinate contributions.
-/

open scoped Classical BigOperators
open ConcreteF.Final
noncomputable section
namespace ConcreteF.TriEnergy

abbrev Cut (S : Type*) := S → Bool

variable {S : Type*}

def complementCut (A : Cut S) : Cut S := fun i => !(A i)

def opposite (S : Type*) : Equiv.Perm (Cut S) :=
  ⟨complementCut, complementCut,
   fun A => funext fun i => Bool.not_not (A i), fun A => funext fun i => Bool.not_not (A i)⟩

variable [Fintype S]

def cutSum (a : S → ℝ) (A : Cut S) : ℝ := ∑ i, if A i then a i else 0

theorem card_cut : Fintype.card (Cut S) = 2 ^ Fintype.card S := by
  change Fintype.card (S → Bool) = _
  rw [Fintype.card_fun, Fintype.card_bool]

theorem cut_complement (a : S → ℝ) (A : Cut S) :
    cutSum a A + cutSum a (complementCut A) = ∑ i, a i := by
  rw [cutSum, cutSum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases h : A i <;> simp [complementCut, h]

namespace Signs

def bit (A : Cut S) (i : S) : ℝ := if A i then 1 else -1

def changed (i : S) (A : Cut S) : Cut S := fun j => if j = i then !(A j) else A j

omit [Fintype S] in
theorem changed_twice (i : S) (A : Cut S) : changed i (changed i A) = A := by
  funext j
  by_cases h : j = i <;> simp [changed,h]

def flipAt (i : S) : Equiv.Perm (Cut S) :=
  ⟨changed i, changed i, changed_twice i, changed_twice i⟩

def value (a : S → ℝ) (s : Finset S) (A : Cut S) := ∑ i ∈ s, bit A i * a i

omit [Fintype S] in
theorem value_changed (a : S → ℝ) {s : Finset S} {i : S} (hi : i ∉ s) (A : Cut S) :
    value a s (changed i A) = value a s A := by
  refine Finset.sum_congr rfl fun j hj => ?_
  have h : j ≠ i := fun eq => hi (eq ▸ hj)
  simp [bit, changed, h]

theorem value_cut (a : S → ℝ) (A : Cut S) :
    value a Finset.univ A = cutSum a A - cutSum a (complementCut A) := by
  rw [cutSum, cutSum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases h : A i <;> simp [bit,complementCut,h]

theorem step (a : S → ℝ) {s : Finset S} {i : S} (hi : i ∉ s) (g : ℝ → ℝ) :
    (𝔼 A, g (value a (insert i s) A)) =
      𝔼 A, (g (value a s A + a i) + g (value a s A - a i)) / 2 := by
  have h (A : Cut S) :
      value a (insert i s) A = bit A i * a i + value a s A :=
    Finset.sum_insert hi
  have h' : (𝔼 A, g (value a (insert i s) A)) =
      𝔼 A, g (value a (insert i s) (changed i A)) :=
    (Fintype.expect_equiv (flipAt i) _ _ (fun _ => rfl)).symm
  calc
    _ = ((𝔼 A, g (value a (insert i s) A)) +
         (𝔼 A, g (value a (insert i s) (changed i A)))) / 2 := by rw [← h']; ring
    _ = _ := by
      rw [← Finset.expect_add_distrib, Finset.expect_div]
      refine Finset.expect_congr rfl fun A _ => ?_
      rw [h, h, value_changed _ hi]
      cases eq : A i <;>
        simp [bit, changed, eq, sub_eq_add_neg, add_comm]

def moment (a : S → ℝ) (s : Finset S) (n : ℕ) := 𝔼 A, (value a s A)^n

theorem mom2_step (a : S → ℝ) {s : Finset S} {i : S} (hi : i ∉ s) :
    moment a (insert i s) 2 = moment a s 2 + a i ^ 2 := by
  rw [moment, step a hi (fun x => x^2), moment, ← Fintype.expect_const (ι := Cut S) (a i ^ 2),
    ← Finset.expect_add_distrib]
  exact Finset.expect_congr rfl fun _ _ => by ring

theorem mom4_step (a : S → ℝ) {s : Finset S} {i : S} (hi : i ∉ s) :
    moment a (insert i s) 4 = moment a s 4 + (6*a i ^ 2)*moment a s 2 + a i ^ 4 := by
  rw [moment, step a hi (fun x => x^4), moment, moment,
    ← Fintype.expect_const (ι := Cut S) (a i ^ 4), Finset.mul_expect,
    ← Finset.expect_add_distrib, ← Finset.expect_add_distrib]
  exact Finset.expect_congr rfl fun _ _ => by ring

theorem mom6_step (a : S → ℝ) {s : Finset S} {i : S} (hi : i ∉ s) :
    moment a (insert i s) 6 = moment a s 6 + (15*a i ^ 2)*moment a s 4 +
      (15*a i ^ 4)*moment a s 2 + a i ^ 6 := by
  rw [moment, step a hi (fun x => x^6), moment, moment, moment,
    ← Fintype.expect_const (ι := Cut S) (a i ^ 6), Finset.mul_expect, Finset.mul_expect,
    ← Finset.expect_add_distrib, ← Finset.expect_add_distrib, ← Finset.expect_add_distrib]
  exact Finset.expect_congr rfl fun _ _ => by ring

theorem mom8_step (a : S → ℝ) {s : Finset S} {i : S} (hi : i ∉ s) :
    moment a (insert i s) 8 = moment a s 8 + (28*a i ^ 2)*moment a s 6 +
      (70*a i ^ 4)*moment a s 4 + (28*a i ^ 6)*moment a s 2 + a i ^ 8 := by
  rw [moment, step a hi (fun x => x^8), moment, moment, moment, moment,
    ← Fintype.expect_const (ι := Cut S) (a i ^ 8), Finset.mul_expect,
    Finset.mul_expect, Finset.mul_expect, ← Finset.expect_add_distrib,
    ← Finset.expect_add_distrib, ← Finset.expect_add_distrib, ← Finset.expect_add_distrib]
  exact Finset.expect_congr rfl fun _ _ => by ring

def varSum (a : S → ℝ) (s : Finset S) := ∑ i ∈ s, a i ^ 2

omit [Fintype S] in
theorem var_nn (a : S → ℝ) (s : Finset S) : 0 ≤ varSum a s :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [Fintype S] in
theorem var_step (a : S → ℝ) {s : Finset S} {i : S} (hi : i ∉ s) :
    varSum a (insert i s) = a i ^ 2 + varSum a s := Finset.sum_insert hi

theorem mom2 (a : S → ℝ) (s : Finset S) :
    moment a s 2 = varSum a s := by
  induction s using Finset.induction_on with
  | empty => simp [moment, value, varSum]
  | @insert i s hi ih => rw [mom2_step a hi, var_step a hi, ih, add_comm]

theorem mom4 (a : S → ℝ) (s : Finset S) :
    moment a s 4 = 3 * varSum a s ^ 2 - 2 * ∑ i ∈ s, a i ^ 4 := by
  induction s using Finset.induction_on with
  | empty => simp [moment, value, varSum]
  | @insert i s hi ih =>
    rw [mom4_step a hi, var_step a hi, ih, mom2, Finset.sum_insert hi]
    ring

theorem mom4_le (a : S → ℝ) (s : Finset S) :
    moment a s 4 ≤ 3 * varSum a s ^ 2 := by
  rw [mom4]
  exact sub_le_self _ (by positivity)

theorem mom6_le (a : S → ℝ) (s : Finset S) :
    moment a s 6 ≤ 15 * varSum a s ^ 3 := by
  induction s using Finset.induction_on with
  | empty => simp [moment, value, varSum]
  | @insert i s hi ih =>
    rw [mom6_step a hi, var_step a hi, mom2]
    have v := var_nn a s
    have b := mul_le_mul_of_nonneg_left (mom4_le a s) (show 0 ≤ 15 * a i ^ 2 by positivity)
    have r : 0 ≤ 30 * a i ^ 4 * varSum a s + 14 * a i ^ 6 := by positivity
    linarith only [ih,b,r]

theorem mom8_le (a : S → ℝ) (s : Finset S) :
    moment a s 8 ≤ 105 * varSum a s ^ 4 := by
  induction s using Finset.induction_on with
  | empty => simp [moment, value, varSum]
  | @insert i s hi ih =>
    rw [mom8_step a hi, var_step a hi, mom2]
    have v := var_nn a s
    have b := mul_le_mul_of_nonneg_left (mom6_le a s) (show 0 ≤ 28 * a i ^ 2 by positivity)
    have c := mul_le_mul_of_nonneg_left (mom4_le a s) (show 0 ≤ 70 * a i ^ 4 by positivity)
    have r : 0 ≤ 420 * a i ^ 4 * varSum a s ^ 2 + 392 * a i ^ 6 * varSum a s +
      104 * a i ^ 8 := by positivity
    linarith only [ih,b,c,r]

#print axioms mom2
#print axioms mom4
#print axioms mom6_le
#print axioms mom8_le
end Signs
end ConcreteF.TriEnergy
