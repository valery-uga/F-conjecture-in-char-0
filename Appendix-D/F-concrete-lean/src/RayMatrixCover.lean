import RayMatrixCore

/-! # The cell bound for a single weighted rectangular matrix -/
open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.TriEnergy.Tree
noncomputable section
namespace ConcreteF.RayMatrix

variable {B Y : Type*} [Fintype B] [Fintype Y]
  {q : B → ℝ} {p : Y → ℝ} {D n : ℕ} {δ : ℝ}

def score (p : Y → ℝ) (q : B → ℝ) (K : Y → B → ℝ) (a b : B → ℝ) (z : Y → ℝ) :=
  wgt p (fun y => 2*z y*(image q K a y-image q K b y) - (z y)^2*rowSq q K y)

theorem score_small (hq : IsLaw q) (hp : IsLaw p)
    (K : Y → B → ℝ) {a b : B → ℝ} (z : Y → ℝ)
    (ha : energy p (image q K a) ≤ δ^2) (hb : energy p (image q K b) ≤ δ^2) :
    score p q K a b z ≤ energy p z + 4*δ^2 := by
  have t : score p q K a b z ≤
      energy p z + 2*energy p (image q K a) + 2*energy p (image q K b) := by
    unfold score energy
    rw [← mul_wgt,← mul_wgt,← wgt_add,← wgt_add]
    apply wgt_mono hp.nn
    intro y
    have r : 0 ≤ rowSq q K y := energy_nn hq _
    linarith only [sq_nonneg (z y - (image q K a y-image q K b y)),
      sq_nonneg (image q K a y+image q K b y),mul_nonneg (sq_nonneg (z y)) r]
  linarith only [ha,hb,t]

theorem code_aux (hq : IsLaw q) (hp : IsLaw p) (hd : 0 < D)
    (n : ℕ) (K : Y → B → ℝ)
    (total : wgt p (rowSq q K) ≤ n*δ^2) :
    ∃ code : (B → ℝ) → Cells D n, ∀ a b, UnitBound a → UnitBound b →
      code a = code b → ∀ z,
      score p q K a b z ≤ energy p z + 4*δ^2 + n*((D:ℝ)⁻¹)^2 := by
  induction n generalizing K with
  | zero =>
    refine ⟨fun _ _ => 0, fun a b ha hb _ z => ?_⟩
    have small (u : B → ℝ) (hu : UnitBound u) : energy p (image q K u) ≤ δ^2 := by
      have d := trace_step hq hp K hu
      have h : 0 ≤ wgt p (rowSq q (residual q K u)) := wgt_nn hp.nn (fun _ => energy_nn hq _)
      rw [Nat.cast_zero,zero_mul] at total
      linarith only [d,h,total,sq_nonneg δ]
    simpa using score_small hq hp K z (small a ha) (small b hb)
  | succ n ih =>
    by_cases small : ∀ u, UnitBound u → energy p (image q K u) ≤ δ^2
    · exact ⟨fun _ _ => 0, fun a b ha hb _ z =>
        (score_small hq hp K z (small a ha) (small b hb)).trans
          (le_add_of_nonneg_right (by positivity))⟩
    push Not at small
    obtain ⟨u,hu,large⟩ := small
    have tot : wgt p (rowSq q (residual q K u)) ≤ n*δ^2 := by
      rw [Nat.cast_succ] at total
      linarith only [total,large,trace_step hq hp K hu]
    obtain ⟨c,ok⟩ := ih _ tot
    let h := fun a => stamp D (dot q u a)
    refine ⟨fun a => Fin.cons (h a) (c a),fun a b ha hb eq z => ?_⟩
    have e1 : h a = h b := by simpa using congrFun eq 0
    have e2 : c a = c b := funext fun i => by simpa using congrFun eq i.succ
    have step : score p q K a b z ≤ score p q (residual q K u) a b z + ((D:ℝ)⁻¹)^2 :=
      residual_test hq hp K hu hd ha hb e1 z
    rw [Nat.cast_succ]
    linarith only [step,ok a b ha hb e2 z]

theorem score_lower (hq : IsLaw q) (hp : IsLaw p)
    (K : Y → B → ℝ) (range : ∀ y, UnitBound (K y)) (a b : B → ℝ) :
    let d := fun y => image q K a y - image q K b y
    let z := fun y => d y / 2
    energy p d / 2 ≤ score p q K a b z - energy p z := by
  intro d z
  unfold score energy
  rw [div_eq_mul_inv,← wgt_mul,← wgt_sub]
  apply wgt_mono hp.nn
  intro y
  have h : rowSq q K y ≤ 1 := energy_bound hq (range y)
  have h0 := mul_le_mul_of_nonneg_left h (sq_nonneg (d y))
  dsimp only [d,z] at *
  linarith only [h0]

theorem code_matrix (hq : IsLaw q) (hp : IsLaw p) (hd : 0 < D)
    (enough : 4 ≤ D*δ^2) (K : Y → B → ℝ) (range : ∀ y, UnitBound (K y)) :
    ∃ code : (B → ℝ) → Cells D D, ∀ a b, UnitBound a → UnitBound b →
      code a = code b → energy p (fun y => image q K a y - image q K b y) ≤ 9*δ^2 := by
  have t : wgt p (rowSq q K) ≤ 1 := hp.le (fun y => energy_bound hq (range y))
  obtain ⟨c,h⟩ := code_aux hq hp hd D K (δ := δ) (t.trans (by linarith))
  refine ⟨c,fun a b ha hb eq => ?_⟩
  let d := fun y => image q K a y - image q K b y
  have low : energy p d / 2 ≤
      score p q K a b (fun y => d y/2) - energy p (fun y => d y/2) :=
    score_lower hq hp K range a b
  have pos : 0 < (D:ℝ) := Nat.cast_pos.mpr hd
  have budget : (D:ℝ) * ((D:ℝ)⁻¹)^2 ≤ δ^2/4 := by
    field_simp
    linarith only [enough]
  exact show energy p d ≤ 9*δ^2 by
    linarith only [low,h a b ha hb eq (fun y => d y/2),budget,sq_nonneg δ]

#print axioms code_matrix
end ConcreteF.RayMatrix
