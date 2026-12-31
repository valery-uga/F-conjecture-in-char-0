import WordLine
import RayPatternWord

/-!
# A single word length before the choice of opposite pairs

Write q/256 = 1/u. For all the lists of up to 16u² pairs returned
by the one-ray estimate, use the same length H₂[id](u). This is
independent of the affine laws and of the coloring on that ray.
-/
open scoped Classical
open ExplicitCurve (P)
open ConcreteF.WordEst ConcreteF.Windows
noncomputable section
namespace ConcreteF.RayPattern
set_option maxHeartbeats 850000
variable {k : Type} {u n : ℕ} {q : ℝ}

theorem word_precision (hu : 256 ≤ u) (hq : q/256 = (u:ℝ)⁻¹) :
    (P u:ℝ)⁻¹ ≤ q^2/2^24 * (u:ℝ)⁻¹ := by
  have hp : (0:ℝ) < u := Nat.cast_pos.mpr (by omega)
  have h : q = 256*(u:ℝ)⁻¹ := by linarith
  have b : 256*u^3 ≤ P u :=
    (Nat.mul_le_mul_right (u^3) hu).trans
      ((pow_succ' u 3).symm.le.trans (Row.Sc.pow_le_P (by omega) (by decide)))
  have m : 256*(u:ℝ)^3 ≤ P u := by exact_mod_cast b
  rw [h]
  exact (inv_anti₀ (by positivity) m).trans_eq (by field_simp; norm_num)

theorem word_card (hu : 256 ≤ u) (E : Finset (k×k)) (le : E.card ≤ 16*u^2) :
    Fintype.card (Alpha E) ≤ P u := by
  rw [alpha_card]
  have x : 2 ≤ u^2 := (by omega : 2 ≤ u).trans (Nat.le_self_pow (by decide) _)
  have y : 17*u^2 ≤ u^3 := by rw [pow_succ' u 2]; exact Nat.mul_le_mul_right _ (by omega)
  exact (show E.card+2 ≤ 17*u^2 by omega).trans
    (y.trans (Row.Sc.pow_le_P (by omega) (by decide)))

theorem ray_lines (hu : 256 ≤ u) (hq : q/256 = (u:ℝ)⁻¹) (hn : jump 2 u ≤ n)
    (pairs : Finset (k×k)) :
    ∀ E ⊆ pairs, E.Nonempty → E.card ≤ 16*u^2 →
      DenseLine (Alpha E) n (q^2/2^24 * (u:ℝ)⁻¹) := by
  intro E _ _ le
  have hh : jump 1 (P u) ≤ n :=
    ((jump 1).mono (P_le_jump 1 u)).trans ((jump_twice 1 u).trans hn)
  exact density_line (Alpha E) ((by omega : 100 ≤ u).trans (P.grows u))
    (word_card hu E le) (word_precision hu hq) hh

#print axioms word_precision
#print axioms word_card
#print axioms ray_lines
end ConcreteF.RayPattern
