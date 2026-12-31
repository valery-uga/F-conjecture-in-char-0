import ChildSideDefs
import ChildSideCount
import PencilTrianglesFrame

/-! # Resource estimates and transferring a base witness to the child table -/
open scoped Classical
open ExplicitCurve
open ConcreteF.Final ConcreteF.Child ConcreteF.JointWindow
open ConcreteF.TriEnergy ConcreteF.TriEnergy.Signed
open ConcreteF.TriEnergy.Residual.FixedField
open ConcreteF.Pencil (frame frame_norm frameRow frame_drift)
noncomputable section
namespace ConcreteF.ChildSide
set_option maxHeartbeats 1300000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {T : Table Ground} {δ b : ℝ} {A x p : ℕ}
    {f : T.Point → ℝ}

theorem params (pos : 0 < δ) (small : δ ≤ 1) (bp : 0 < b) :
    Valid (beta δ b) (tau δ) (eta δ b) ∧
      2*(reps δ b:ℝ)^2*beta δ b ≤ δ := by
  have nr : 1 ≤ (reps δ b:ℝ) := by exact_mod_cast reps_pos pos bp
  have den : 1 ≤ 2*(reps δ b:ℝ)^2 := by linarith only [one_le_pow₀ nr (n:=2)]
  have dp : 0 < 2*(reps δ b:ℝ)^2 := zero_lt_one.trans_le den
  have be : 0 < beta δ b := div_pos pos dp
  have bu : beta δ b ≤ 1 := (div_le_self pos.le den).trans small
  have tp : 0 < tau δ := by unfold tau; positivity
  have tu : tau δ ≤ 1 := by unfold tau; linarith only [pow_le_one₀ pos.le small (n:=3)]
  have v : Valid (beta δ b) (tau δ) 1 := ⟨be,bu,tp,tu,zero_lt_one,le_rfl⟩
  refine ⟨⟨be,bu,tp,tu,?_,?_⟩,(mul_div_cancel₀ _ dp.ne').le⟩
  · exact div_pos (mul_pos be v.level_pos) (by norm_num)
  unfold eta rate
  linarith only [mul_le_one₀ bu v.level_pos.le (v.smaller.trans tu)]

theorem pay_budget (big : primeP ≤ x) (len : length δ b ≤ x) :
    JointWindow.budget (beta δ b) (tau δ) (eta δ b) (E (E x)+1) ≤ K x := by
  have h := Windows.Regular.p100 big
  have l := (E.grows x).trans (E.grows (E x))
  have w := CRT.Within.start (by omega : 2 ≤ E (E x)) (le_refl _)
  exact ((w.add (w.weaken (by omega : 1 ≤ E (E x)))).add
    ((w.weaken (by omega : 3 ≤ E (E x))).mul (w.weaken (len.trans l)))).pay (by omega)

theorem additive {a : ℕ} (big : primeP ≤ A) (aa : A ≤ a) (ax : a ≤ x)
    (few : count δ b ≤ P A) (len : length δ b ≤ A) :
    ∃ y : Fin (count δ b) → Ground, Function.Injective y ∧
      ∀ i, y i ∈ addWin (sites a) (shrink (beta δ b) (tau δ) (eta δ b) (width a))
        (E (E x)+1) := by
  have bx := big.trans (aa.trans ax)
  have exp := E.grows x
  refine samples_add (bx.trans exp) ?_ ?_ (few.trans (P.mono (aa.trans (ax.trans exp))))
  · exact fun p hp => samples_cap (E x) p (sites_mono (ax.trans exp) hp)
  exact (samples_shrink bx (len.trans (aa.trans ax))).trans
    (div_le_div_of_nonneg_right (width_mono (big.trans aa) ax) (by positivity))

def pull (T : Table Ground) (m : Posn Ground) (f : T.Point → ℝ) :
    (frame T m).Point → ℝ := shift T m⁻¹ f

theorem undo (T : Table Ground) (m : Posn Ground) (f : T.Point → ℝ) :
    shift T m (pull T m f) = f := by
  rw [pull,← shift_mul,mul_inv_cancel,shift_one]

theorem pull_at (T : Table Ground) (m : Posn Ground) (f : T.Point → ℝ) (i : T.Active) :
    atCore (frame T m) (pull T m f) (frameRow T m i) = atCore T f i :=
  congrFun (undo T m f) (row T T.core i)

theorem pull_unit (m : Posn Ground) (hf : UnitVector T f) :
    UnitVector (frame T m) (pull T m f) := by
  have g := unit_shift hf m⁻¹
  refine ⟨g.finite,g.nn,g.upper,?_⟩
  rw [← frame_norm,undo]
  exact hf.norm

theorem pull_move (m : Posn Ground) (f : T.Point → ℝ) (D : Posn Ground) :
    rootNorm (frame T m) (shift (frame T m) D (pull T m f) - pull T m f) =
      rootNorm T (shift T (m*D*m⁻¹) f-f) := by
  rw [← frame_drift T m _ (show m*D = m*D*m⁻¹*m by group),undo]

#print axioms params
#print axioms additive
#print axioms pay_budget
#print axioms pull_move
end ConcreteF.ChildSide
