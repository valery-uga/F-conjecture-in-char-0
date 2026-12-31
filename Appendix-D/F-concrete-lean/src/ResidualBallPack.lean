import ResidualBall

/-!
# Small-ball probability by packing

At a nonarchimedean place we can dispense with exact formulas for
volumes and with a choice of uniformizer. The local norm of any
nonzero contracting element supplies arbitrarily many disjoint
translates of the discarded ball, all preserving the original law.
-/
open MeasureTheory Set Metric
open scoped Classical BigOperators
noncomputable section
namespace ConcreteF.TriEnergy.Residual

variable {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K]
    [IsUltrametricDist K] {c u a : K} {r b t : ℝ} {N : ℕ}

theorem ballLaw_translate_mass (c : K) (hr : 0 < r) (b : ℝ)
    (x : K) (hx : ‖x‖ ≤ r) :
    (ballLaw c r hr).real (closedBall x b) =
      (ballLaw c r hr).real (closedBall 0 b) := by
  have m : MeasurePreserving (fun y => y+x) (ballLaw c r hr) (ballLaw c r hr) :=
    ⟨by fun_prop,ballLaw_shift hr hx⟩
  have eq : (fun y => y+x) ⁻¹' closedBall x b = closedBall 0 b := by
    ext y
    simp [mem_closedBall,dist_eq_norm]
  have h := m.measureReal_preimage
    (measurableSet_closedBall (x := x) (ε := b)).nullMeasurableSet
  rwa [eq,eq_comm] at h

omit [ProperSpace K] [MeasurableSpace K] [BorelSpace K] in
theorem norm_separated {x y : K} (s : b < ‖x‖) (ne : ‖y‖ < ‖x‖) :
    Disjoint (closedBall x b) (closedBall y b) := by
  refine Set.disjoint_left.mpr fun z hx hy => ?_
  have xy := (IsUltrametricDist.dist_triangle_max x z y).trans
    (max_le (by rw [dist_comm]; exact mem_closedBall.mp hx) (mem_closedBall.mp hy))
  have le := IsUltrametricDist.dist_triangle_max x y 0
  rw [dist_zero_right,dist_zero_right] at le
  exact (max_lt (xy.trans_lt s) ne).not_ge le

theorem ballLaw_packing (c : K) (hr : 0 < r) (z : Fin N → K)
    (inside : ∀ i, ‖z i‖ ≤ r) (large : ∀ i, b < ‖z i‖)
    (sep : StrictAnti (fun i => ‖z i‖)) :
    (N:ℝ) * (ballLaw c r hr).real (closedBall 0 b) ≤ 1 := by
  let D := fun i => closedBall (z i) b
  have dis : Pairwise (Function.onFun Disjoint D) := by
    intro i j ne
    rcases lt_or_gt_of_ne ne with h|h
    · exact norm_separated (large i) (sep h)
    exact (norm_separated (large j) (sep h)).symm
  have h : (ballLaw c r hr).real (⋃ i, D i) ≤ 1 := measureReal_le_one
  rw [measureReal_iUnion_fintype dis (fun _ => measurableSet_closedBall)] at h
  simpa only [D,fun i => ballLaw_translate_mass c hr b (z i) (inside i),Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using h

theorem ballLaw_small (c : K) (hr : 0 < r) (hu : u ≠ 0) (small : ‖u‖ ≤ r)
    (ha : a ≠ 0) (cont : ‖a‖ < 1) (cnt : 1 ≤ (N:ℝ)*t) :
    (ballLaw c r hr).real (closedBall 0 (‖u‖*‖a‖^N)) ≤ t := by
  have u0 := norm_pos_iff.mpr hu
  have a0 := norm_pos_iff.mpr ha
  have decay : StrictAnti (fun i : ℕ => ‖u‖*‖a‖^i) := by
    apply strictAnti_nat_of_succ_lt
    intro n
    rw [pow_succ,← mul_assoc]
    exact mul_lt_of_lt_one_right (by positivity) cont
  let z (i : Fin N) := u*a^i.val
  have norm (i : Fin N) : ‖z i‖ = ‖u‖*‖a‖^i.val := by simp only [z,norm_mul,norm_pow]
  have inside (i : Fin N) : ‖z i‖ ≤ r := by
    rw [norm]
    exact (mul_le_of_le_one_right u0.le (pow_le_one₀ a0.le cont.le)).trans small
  have large (i : Fin N) : ‖u‖*‖a‖^N < ‖z i‖ := by rw [norm]; exact decay i.isLt
  have sep : StrictAnti (fun i => ‖z i‖) := by
    intro i j h
    simp only [norm]
    exact decay h
  have pos : (0:ℝ) < N := by
    by_contra! h
    have zer := le_antisymm h (Nat.cast_nonneg N)
    rw [zer,zero_mul] at cnt
    exact one_pos.not_ge cnt
  exact (mul_le_mul_iff_right₀ pos).mp
    ((ballLaw_packing c hr z inside large sep).trans cnt)

#print axioms ballLaw_small
end ConcreteF.TriEnergy.Residual
