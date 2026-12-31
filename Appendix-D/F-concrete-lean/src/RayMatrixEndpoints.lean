import RayMatrixError

/-! # Selecting an endpoint of each color with a small kernel error -/

open scoped Classical
open ConcreteF.Final ConcreteF.RayLaw
noncomputable section
namespace ConcreteF.RayMatrix

variable {δ η c : ℝ} {M D L m : ℕ}

theorem Sizes.cube (size : Sizes η δ D M L m) : δ ≤ η^3/1024 := by
  have pos := size.eta_pos
  have h : η^7 ≤ 1/1024 := (pow_le_pow_left₀ pos.le size.eta_small 7).trans (by norm_num)
  exact size.fine.trans (by linarith only [mul_le_mul_of_nonneg_left h (pow_nonneg pos.le 3)])

theorem Sizes.square (size : Sizes η δ D M L m) : δ ≤ η^2/16 := by
  have h := mul_le_mul_of_nonneg_right size.eta_small (sq_nonneg η)
  linarith only [size.cube,h,sq_nonneg η]

theorem Sizes.mean_cost (size : Sizes η δ D M L m) : δ+δ^2 ≤ η := by
  have e := mul_le_mul_of_nonneg_right size.eta_small size.eta_pos.le
  have p := mul_le_mul_of_nonneg_right size.small size.pos.le
  linarith only [size.square,e,p,size.eta_pos]

theorem Sizes.pick_cost (size : Sizes η δ D M L m) : 804*δ^2 < η*(η^2/16)^2 := by
  have h := pow_le_pow_left₀ size.pos.le size.cube 2
  have s := mul_le_mul_of_nonneg_right size.eta_small (pow_nonneg size.eta_pos.le 5)
  linarith only [h,s,pow_pos size.eta_pos 5]

theorem Sizes.gain_cost (size : Sizes η δ D M L m) {ρ : ℝ} (low : 4*η ≤ c)
    (large : η ≤ ρ) :
    2*η^2 + 4*δ^2 + 4*(η^2/16) + (δ+5*δ^2) < c*ρ := by
  have h := mul_le_mul low large size.eta_pos.le
    ((mul_pos (by norm_num : (0:ℝ) < 4) size.eta_pos).le.trans low)
  linarith only [h,size.square,mul_le_mul_of_nonneg_right size.small size.pos.le,
    sq_pos_of_pos size.eta_pos]

variable {k : Type*} [Field k] {X H Z R : Law k} {f g : k → ℝ}
    {K : k → k → ℝ}

omit [Field k] in
theorem Binary.range (bin : Binary f) (x : k) : f x ∈ Set.Icc (0:ℝ) 1 := by
  rcases bin x with h|h <;> simp [h]

omit [Field k] in
theorem Binary.unit (bin : Binary f) : UnitBound f := by
  intro x
  rw [abs_of_nonneg (bin.range x).1]
  exact (bin.range x).2

theorem mean_abs (X : Law k) {g : k → ℝ} {e : ℝ} (he : 0 ≤ e)
    (h : X.avg (fun x => (g x)^2) ≤ e^2) : X.avg (fun x => |g x|) ≤ e := by
  have s := avg_square X (fun x => |g x|)
  simp only [sq_abs] at s
  exact le_of_sq_le_sq (s.trans h) he

theorem Flat.near (flat : Flat X R f c δ) (pos : 0 < δ) :
    X.avg (fun w => |smoothed R f w-c|) ≤ δ :=
  mean_abs X pos.le flat

theorem Flat.raw (flat : Flat X R f c δ) (pos : 0 < δ) (hf : UnitBound f)
    (mult : ∀ r ∈ R.support, Scale X (δ^2) r) :
    |X.avg f - c| ≤ δ+δ^2 := by
  have a : |X.avg (smoothed R f) - c| ≤ δ := by
    have t := (avg_abs X (fun x => smoothed R f x-c)).trans (flat.near pos)
    rwa [X.avg_sub,X.avg_const] at t
  have b : |X.avg (smoothed R f) - X.avg f| ≤ δ^2 := by
    unfold smoothed
    rw [X.swap,← R.avg_const (X.avg f)]
    exact avg_diff R (fun r hr => mult r hr f hf)
  rw [abs_sub_comm] at b
  exact (abs_sub_le _ _ _).trans ((add_le_add b a).trans_eq (add_comm _ _))

theorem pick_endpoint (size : Sizes η δ D M L m) (X : Law k) (P : k → Prop)
    (many : η ≤ X.avg (fun x => flag (P x))) (nn : ∀ x, 0 ≤ g x)
    (small : X.avg g ≤ 804*δ^2) :
    ∃ x ∈ X.support, P x ∧ g x ≤ (η^2/16)^2 := by
  by_contra! fail
  have h : X.avg (fun x => flag (P x)*(η^2/16)^2) ≤ X.avg g := by
    refine X.avg_mono fun x hx => ?_
    by_cases p : P x
    · rw [flag_true p,one_mul]; exact (fail x hx p).le
    rw [flag_false p,zero_mul]
    exact nn x
  rw [X.avg_mul] at h
  exact (size.pick_cost.not_ge ((mul_le_mul_of_nonneg_right many (sq_nonneg _)).trans
    (h.trans small)))

theorem endpoints (size : Sizes η δ D M L m) (bin : Binary f)
    (low : 4*η ≤ c) (high : c ≤ 1-4*η) (flat : Flat X R f c δ)
    (mult : ∀ r ∈ R.support, Scale X (δ^2) r)
    (small : X.avg (err H Z K f (mean X f)) ≤ 804*δ^2) :
    ∃ x ∈ X.support, f x = 1 ∧ err H Z K f (mean X f) x ≤ (η^2/16)^2 ∧
      ∃ y ∈ X.support, f y = 0 ∧ err H Z K f (mean X f) y ≤ (η^2/16)^2 := by
  have near := abs_le.mp ((flat.raw size.pos bin.unit mult).trans size.mean_cost)
  have one : η ≤ X.avg (fun x => flag (f x = 1)) := by
    have eq : X.avg (fun x => flag (f x = 1)) = X.avg f := by
      apply X.congr
      intro x _
      rcases bin x with h|h <;> simp [h]
    rw [eq]
    linarith only [low,near.1,size.eta_pos]
  have zero : η ≤ X.avg (fun x => flag (f x = 0)) := by
    have eq : X.avg (fun x => flag (f x = 0)) = X.avg (fun x => 1-f x) := by
      apply X.congr
      intro x _
      rcases bin x with h|h <;> simp [h]
    rw [eq,X.avg_sub,X.avg_const]
    linarith only [high,near.2,size.eta_pos]
  have nn (x : k) : 0 ≤ err H Z K f (mean X f) x :=
    add_nonneg (opSq_nn _ _ _ _) (opSq_nn _ _ _ _)
  obtain ⟨x,hx,h1,s⟩ := pick_endpoint size X (fun x => f x = 1) one nn small
  exact ⟨x,hx,h1,s,pick_endpoint size X (fun x => f x = 0) zero nn small⟩

#print axioms endpoints
end ConcreteF.RayMatrix
