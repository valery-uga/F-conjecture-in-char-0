import RayPatternStage

/-! # From flatness on one ray to the cardinal estimate, without any extra input laws -/
open scoped Classical
open ConcreteF.Final ConcreteF.RayLaw ConcreteF.RayMatrix ConcreteF.Windows
open ConcreteF.RayInitial (Rows read clearOn)
open RationalSections.Compactness (Paint)
open ExplicitCurve (E)
noncomputable section
namespace ConcreteF.RayPattern.Bundle
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000
variable {u b : ℕ} {q : ℝ} {R : Law Ground}
variable (B : Bundle u b q R)

theorem tsmall (j : ℕ) (hj : j < u^20) (x : Ground) (hx : x ∈ (B.T (j+1)).support) :
    Cheap omegaK (jump 12 b) x :=
  opSet_mono omegaK ((pay_pre b).trans (jump_order (by decide : 3 ≤ 12) b))
    (B.pre.xs j hj x hx)

theorem hsmall (x : Ground) (hx : x ∈ B.H.support) :
    Cheap omegaK (jump 12 b) x :=
  opSet_mono omegaK ((pay_pre b).trans (jump_order (by decide : 3 ≤ 12) b))
    (B.pre.hs x hx)

theorem ismall {c : Ground} (cc : c=0 ∨ c=1) {i : Ground}
    (mem : i ∈ indices (RayCount.indices B.V) c) :
    Cheap omegaK (jump 8 b) i := by
  have lo : 100 ≤ b := (show 100 ≤ 256 by decide).trans (B.hu.trans B.hb)
  have s := pay_E (x := b) (show 3 < 4 by decide)
  have p := pay_four lo (by decide : 4 < 8)
  have h (t : Ground) (ht : t ∈ RayCount.indices B.V) : Cheap omegaK (E (jump 3 b)+2) t :=
    RayCount.idx_depth B.sample.vsmall t ht
  have hc : Cheap omegaK (E (jump 3 b)+2) c := by
    rcases cc with rfl | rfl
    · exact cheap_zero _ _
    · exact cheap_one _ _
  exact (index_depth h hc mem).rise (by omega)

variable {a s : ℕ} {G : Law Ground} {c : Ground} {A : Finset Ground}

theorem few_table (U : Table Ground) (p : Paint) (rev : Bool)
    (W : Rows U a G → Prop)
    (amps : ∀ h ∈ G.support, Cheap omegaK s h)
    (late : jump 12 b ≤ s) (room : s+14 ≤ a) (law : U.tests omegaK a)
    (cc : c = 0 ∨ c = 1) (cm : c ∈ RayCount.indices B.V)
    (incl : ∀ y : Ground, y ≠ 0 → Cheap omegaK (s+6) y → y ∈ A)
    (good : ∀ i, W i → 0 < U.weights i.1.2 ∧ read U a G p i 0 = 1 ∧
        clearOn (RayCount.indices B.V) A (read U a G p i))
    (flat : ∀ i, W i → OnRay (read U a G p i) i.2.val c B.T R B.Z
       (u^20) (u:ℝ)⁻¹ (((u:ℝ)⁻¹)^10)) :
    RayCount.Few rev B.V
      (fun i => Eligible (read U a G p i) i.2.val c B.Y B.Z (u:ℝ)⁻¹
        (indices (RayCount.indices B.V) c)) W (q^2/2^24) := by
  have lo : 100 ≤ b := (show 100 ≤ 256 by decide).trans (B.hu.trans B.hb)
  have pos : (1:ℝ) < u := by exact_mod_cast (show 1 < u by have := B.hu; omega)
  have e : (((u:ℝ)⁻¹)^10)^2 < (u:ℝ)⁻¹ := by
    rw [precision_eq, ← one_div, ← one_div]
    apply one_div_lt_one_div_of_lt (by linarith only [pos])
    have uu := B.hu
    have b' : u < u^2 := by
      rw [sq]
      exact (show u < 2*u by omega).trans_le (Nat.mul_le_mul_right u (by omega))
    exact_mod_cast (b'.trans_le (Nat.pow_le_pow_right (by omega) (show 2 ≤ 20 by decide)))
  have a₀ := pay_E (x := b) (show 3 < 4 by decide)
  have l₀ := pay_four lo (by decide : 4 < 8)
  exact RayPattern.few_table U p rev W B.hu B.hq le_rfl (precision B.hu B.hb 9) e
    B.pre B.sample B.xs (by omega) (pay_four lo (by decide)) B.affine
    ((pay_z b).trans late) amps room law cc cm incl good flat

#print axioms tsmall
#print axioms hsmall
#print axioms ismall
#print axioms few_table
end ConcreteF.RayPattern.Bundle
