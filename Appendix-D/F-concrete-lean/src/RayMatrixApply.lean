import RayMatrixPrefix

/-! # The exact parameters, with the interpolation law drawn last -/
open scoped Classical
open ExplicitCurve (E)
open ConcreteF.RayLaw
noncomputable section
namespace ConcreteF.RayMatrix

variable {k : Type*} [Field k] [CharZero k] {w : k} {T : ℕ → Law k}
  {H Z R : Law k} {f : k → ℝ} {c δ η : ℝ} {u b d n M D L m : ℕ}

theorem exact_prefix (w : k) (hu : 128 ≤ u) (wide : E u ≤ b)
    (hr : ∀ r ∈ R.support, RatFunc.C r ∈ opSet w b) :
    ∃ (T : ℕ → Law k) (H : Law k), Prefix w (beforeZ b) T H R
      (((u:ℝ)⁻¹)^10) (recordCount (4*u^20)) (u^20) := by
  have lower := (hu.trans (E.grows u)).trans wide
  have hl := (small_parameters hu).1.trans ((Budget.ground_le_E _).trans wide)
  have pos : 0 < (↑(u^20:ℕ):ℝ) := Nat.cast_pos.mpr (pow_pos (by omega) _)
  have rate : (b:ℝ)⁻¹ ≤ (((u:ℝ)⁻¹)^10)^2 := by
    rw [precision_eq]
    exact inv_anti₀ pos (Nat.cast_le.mpr hl)
  exact make_prefix w (by omega) ((record_bound hu).trans wide) hl rate hr

theorem Prefix.cover (a : Prefix w d T H R δ M L)
    (size : Sizes η δ D M L m) (dn : d ≤ n) (z : AffineAt w n Z)
    (bin : Binary f) (low : 4*η ≤ c) (high : c ≤ 1-4*η)
    (flat : ∀ j < L, Flat (T (j+1)) R f c δ) (fz : Flat Z R f c δ) :
    ∃ U : Finset (k × k), U.Nonempty ∧ U.card ≤ m ∧ U ⊆ pairSet T H L ∧
      (∀ e ∈ U, f e.1 ≠ f e.2) ∧ uncovered Z f U < η := by
  obtain ⟨U,ne,num,both,last⟩ := one_ray size (a.tests dn z) bin low high flat fz
  exact ⟨U,ne,num,fun e he => mem_pairSet.mpr (both e he).1,fun e he => (both e he).2,last⟩

#print axioms exact_prefix
#print axioms Prefix.cover
#print axioms matrix_bound
#print axioms one_ray
end ConcreteF.RayMatrix
