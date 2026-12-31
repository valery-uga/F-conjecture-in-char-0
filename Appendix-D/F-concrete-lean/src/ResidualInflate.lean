import ResidualOrbit
import ResidualBall

/-!
# Offsetting the negative valuations in an exponent box

Each generator acts at its own list of reserved places. A fixed initial
expansion makes every possible resulting factor at least one in
absolute value. This also gives the size bound needed before choosing
the common refinement mesh.
-/
open MeasureTheory Set
open scoped Classical BigOperators
noncomputable section
namespace ConcreteF.TriEnergy.Residual.Reservation

open Cyclic
variable {J A P B : Type} [Fintype J] {N : ℕ}

section Local
variable [NormedField B]

def protect (a : B) (N : ℕ) := if ‖a‖ < 1 then (a^(N+2))⁻¹ else 1

theorem protect_one (N : ℕ) : protect (1:B) N = 1 := by simp [protect]

theorem protect_lower {a : B} (ha : a ≠ 0) (n : Fin (N+2)) :
    1 ≤ ‖protect a N * a^n.val‖ := by
  have pos := norm_pos_iff.mpr ha
  unfold protect
  split
  next h =>
    rw [norm_mul,norm_inv,norm_pow,norm_pow,inv_mul_eq_div,
      one_le_div (by positivity)]
    exact pow_le_pow_of_le_one pos.le h.le n.isLt.le
  next h =>
    rw [one_mul,norm_pow]
    exact one_le_pow₀ (not_lt.mp h)

theorem protect_upper {a : B} {C : ℝ} (hc : 1 ≤ C) (ha : ‖a‖ ≤ C)
    (hi : ‖a⁻¹‖ ≤ C) (n : Fin (N+2)) :
    ‖protect a N * a^n.val‖ ≤ C^(N+2) := by
  unfold protect
  split
  next h =>
    rw [norm_mul,← inv_pow,norm_pow,norm_pow]
    exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg a) h.le)).trans
      (pow_le_pow_left₀ (norm_nonneg _) hi _)
  next _ =>
    rw [one_mul,norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) ha _).trans
      (pow_le_pow_right₀ hc n.isLt.le)

theorem protected_product (m : J → B) (g : Grid J N) :
    (∏ i, protect (m i) N) * (∏ i, m i ^ (g i).toAdd.val) =
      ∏ i, protect (m i) N * m i ^ (g i).toAdd.val := by rw [Finset.prod_mul_distrib]

theorem protected_lower (m : J → B) (g : Grid J N) (nz : ∀ i, m i ≠ 0) :
    1 ≤ ‖(∏ i, protect (m i) N) * (∏ i, m i ^ (g i).toAdd.val)‖ := by
  rw [protected_product,norm_prod]
  exact Finset.one_le_prod (fun i _ => protect_lower (nz i) (g i).toAdd)

theorem protected_upper (m : J → B) (g : Grid J N) {C : ℝ}
    (hc : 1 ≤ C) (ha : ∀ i, ‖m i‖ ≤ C) (hi : ∀ i, ‖(m i)⁻¹‖ ≤ C) :
    ‖(∏ i, protect (m i) N) * (∏ i, m i ^ (g i).toAdd.val)‖ ≤
      (C^(N+2))^(Fintype.card J) := by
  rw [protected_product,norm_prod]
  have h := Finset.prod_le_prod (s := Finset.univ)
    (fun i _ => norm_nonneg (protect (m i) N * m i ^ (g i).toAdd.val))
    (fun i _ => protect_upper hc (ha i) (hi i) (g i).toAdd)
  simpa only [Finset.prod_const,Finset.card_univ] using h

end Local

abbrev Space (A : Type) {P : Type} (K : P → Type) := (A → ℂ) × (∀ v, K v)

variable {K : P → Type} [∀ v, NormedField (K v)] (T : Set P) (g : J → ∀ v, K v)

def gen (A : Type) (T : Set P) (g : J → ∀ v, K v) (i : J) : Space A K :=
  (1,fun v => if v ∈ T then g i v else 1)

def offset (A : Type) (T : Set P) (g : J → ∀ v, K v) (N : ℕ) : Space A K :=
  (1,fun v => ∏ i, protect ((gen A T g i).2 v) N)

def radiusFactor (A : Type) (T : Set P) (g : J → ∀ v, K v) (n : Grid J N) : Space A K :=
  factor (gen A T g) (offset A T g N) n

def arch (i : A) : Space A K →* ℂ where
  toFun x := x.1 i
  map_one' := rfl
  map_mul' _ _ := rfl

def fin (i : P) : Space A K →* K i where
  toFun x := x.2 i
  map_one' := rfl
  map_mul' _ _ := rfl

theorem radiusFactor_arch (n : Grid J N) : (radiusFactor A T g n).1 = 1 := by
  funext i
  change arch i (radiusFactor A T g n) = 1
  unfold radiusFactor factor point
  simp only [map_mul,map_prod,map_pow]
  have e : arch i (offset A T g N) = 1 := rfl
  have u (j : J) : arch i (gen A T g j) = 1 := rfl
  simp [e,u]

theorem radiusFactor_fin (n : Grid J N) (v : P) :
    (radiusFactor A T g n).2 v = (∏ i, protect ((gen A T g i).2 v) N) *
      (∏ i, (gen A T g i).2 v ^ (n i).toAdd.val) := by
  change fin v (radiusFactor A T g n) = _
  unfold radiusFactor factor point
  simp only [map_mul,map_prod,map_pow]
  rfl

theorem radiusFactor_off (n : Grid J N) {v : P} (hv : v ∉ T) :
    (radiusFactor A T g n).2 v = 1 := by
  rw [radiusFactor_fin]
  simp [gen,hv,protect_one]

theorem radiusFactor_lower (nz : ∀ i v, g i v ≠ 0) (n : Grid J N) (v : P) :
    1 ≤ ‖(radiusFactor A T g n).2 v‖ := by
  rw [radiusFactor_fin]
  refine protected_lower _ n ?_
  intro i
  by_cases h : v ∈ T <;> simp [gen,h,nz]

theorem radiusFactor_nonzero (nz : ∀ i v, g i v ≠ 0) (n : Grid J N) (v : P) :
    (radiusFactor A T g n).2 v ≠ 0 :=
  norm_pos_iff.mp (zero_lt_one.trans_le (radiusFactor_lower T g nz n v))

theorem radiusFactor_upper (n : Grid J N) (v : P) {C : ℝ} (hc : 1 ≤ C)
    (ha : ∀ i, ‖g i v‖ ≤ C) (hi : ∀ i, ‖(g i v)⁻¹‖ ≤ C) :
    ‖(radiusFactor A T g n).2 v‖ ≤ (C^(N+2))^(Fintype.card J) := by
  rw [radiusFactor_fin]
  refine protected_upper _ n hc ?_ ?_
  · intro i
    by_cases h : v ∈ T <;> simp [gen,h,hc,ha]
  intro i
  by_cases h : v ∈ T
  · simpa [gen,h] using hi i
  simp [gen,h,hc]

#print axioms radiusFactor_lower
#print axioms radiusFactor_upper
end ConcreteF.TriEnergy.Residual.Reservation
