import RayMatrixAffine
import CRTArithmetic
import MarksBudgetDepth
import CRTSmall

/-!
# Finite affine-law stages before the polynomial direction set

Each new law tests three operations past the support of the previous
one. A common bound independent of the laws gives enough room for every
test, including the last H draw and both endpoint coordinates.
-/
open scoped Classical
open ExplicitCurve (P E repeatFn)
open ConcreteF.RayLaw
noncomputable section
namespace ConcreteF.RayMatrix

variable {b L j : ℕ}

def grade (b j : ℕ) := repeatFn E.eval (3*j) b

theorem grade_ge (b j : ℕ) : b ≤ grade b j :=
  ExplicitCurve.repeat_size_grows E _ _

theorem grade_mono {j l : ℕ} (b : ℕ) (h : j ≤ l) : grade b j ≤ grade b l :=
  ExplicitCurve.repeat_size E E (ExplicitCurve.srefl _) (Nat.mul_le_mul_left _ h) le_rfl

theorem triple_room {a : ℕ} (ha : 100 ≤ a) : a+3 ≤ E a := by
  have p := Nat.mul_le_mul_right a ha
  have q : a*a ≤ a^a := by
    rw [← sq]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  exact (show a+3 ≤ a^a by omega).trans
    ((CRT.self_pow_le_P (by omega)).trans (Budget.ground_le_E _))

theorem grade_next (hb : 100 ≤ b) (j : ℕ) : E (E (grade b j)) + 3 ≤ grade b (j+1) := by
  have h := ((hb.trans (grade_ge b j)).trans (E.grows _)).trans (E.grows _)
  apply (triple_room h).trans
  rw [grade,grade,mul_add,mul_one]
  exact le_rfl

theorem grade_budget (hb : 100 ≤ b) (hl : L ≤ b) : grade b (L+2) ≤ beforeZ b := by
  have p := Nat.mul_le_mul_right b hb
  have q : b*b ≤ b^b := by
    rw [← sq]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have r := (CRT.self_pow_le_P (by omega : 2 ≤ b)).trans (Budget.ground_le_E _)
  have c : 3*(L+2) ≤ ExplicitCurve.count b := by unfold ExplicitCurve.count; omega
  have large : E ≤ ExplicitCurve.sandwich ExplicitCurve.identity := fun x => E.grows (E x)
  exact ExplicitCurve.repeat_size E _ large c le_rfl

theorem beforeZ_ge (b : ℕ) : b ≤ beforeZ b :=
  (ExplicitCurve.H 0 ExplicitCurve.identity).grows b

variable {k : Type*} [Field k] {w s : k} {T X H Z : Law k}
    {M d dX dH dZ : ℕ} {δ : ℝ}

theorem ratio_depth {u v : ℕ} (hs : RatFunc.C s ∈ opSet w d) (hu : u ≤ d) (hv : v ≤ d) :
    RatFunc.C (ratio s u v) ∈ opSet w (d+2) ∧
    RatFunc.C (ratio s u v * (v:k)) ∈ opSet w (d+3) := by
  have a : RatFunc.C (u:k) ∈ opSet w d := by
    rw [map_natCast]; exact opSet_mono w hu (CRT.nat_depth w _)
  have z : RatFunc.C (v:k) ∈ opSet w d := by
    rw [map_natCast]; exact opSet_mono w hv (CRT.nat_depth w _)
  have t : RatFunc.C (ratio s u v) ∈ opSet w (d+2) := by
    rw [ratio,map_div₀,map_sub]
    exact opSet_div (opSet_mono _ (Nat.le_succ _) hs) (opSet_sub a z)
  exact ⟨t,by rw [map_mul]; exact opSet_mul t (opSet_mono _ (by omega) z)⟩

theorem stage_of_affine [CharZero k]
    (small : ∀ s ∈ T.support, RatFunc.C s ∈ opSet w d)
    (hd : 100 ≤ d) (hm : M ≤ d) (rate : (d:ℝ)⁻¹ ≤ δ^2)
    (x : AffineAt w dX X) (h : AffineAt w dH H) (z : AffineAt w dZ Z)
    (dx : d+3 ≤ dX) (xh : E (E dX) ≤ dH) (hz : dH ≤ dZ) :
    Stage T X H Z δ M := by
  have inc : dX ≤ dH := ((E.grows _).trans (E.grows _)).trans xh
  have xr := inv_rate hd (show d ≤ dX by omega) rate
  have hr := inv_rate hd (show d ≤ dH by omega) rate
  have zr := inv_rate hd (show d ≤ dZ by omega) rate
  refine ⟨fun i hi => h.trans hr (opSet_mono w xh (x.small i hi)),
    fun i hi => z.trans zr (opSet_mono w (xh.trans hz) (x.small i hi)),
    fun i hi => x.trans xr (opSet_mono w (by omega) (small i hi)),?_,?_⟩
  · intro u hu
    apply x.trans xr
    rw [map_natCast]
    exact opSet_mono w (by omega) (CRT.nat_depth w _)
  intro s hs u hu v hv ne
  have nz : ratio s u v ≠ 0 :=
    div_ne_zero (T.nz _ hs) (sub_ne_zero.mpr (fun e => ne (Nat.cast_injective e)))
  obtain ⟨a,c⟩ := ratio_depth (small s hs) (hu.trans hm) (hv.trans hm)
  exact ⟨x.scale xr nz (opSet_mono _ (by omega) a),
    h.scale hr nz (opSet_mono _ (by omega) a), z.scale zr nz (opSet_mono _ (by omega) a),
    x.trans xr (opSet_mono _ dx c)⟩

#print axioms grade_budget
#print axioms stage_of_affine
end ConcreteF.RayMatrix
