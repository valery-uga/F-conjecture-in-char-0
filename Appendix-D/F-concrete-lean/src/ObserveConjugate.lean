import ObserveEnergy

/-! A half-step of an average controls the mean squared displacement. -/
open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.TriEnergy.Spectral
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 700000
variable {k G A : Type*} [Field k] [CommGroup G] [Fintype A] {T : Table k}
    (D : G →* Posn k) {q : A → ℝ} {f : T.Point → ℝ}
variable {e : ℝ}

theorem conjugate (hf : FiniteVec T f) {h v b : Posn k} (conj : b*h = v*b)
    (move : rootNorm T (shift T b f - f) ≤ e) :
    pair T f (shift T h f) ≤ pair T f (shift T v f) + 2*(rootNorm T f*e) := by
  have a := (pair_le T ((hf.shift b).sub hf) (hf.shift (v*b))).trans
    (mul_le_mul move (rootNorm_shift T _ _).le (rootNorm_nn _ _) ((rootNorm_nn _ _).trans move))
  rw [pair_sub_left T ((hf.shift b)) hf,←conj,shift_mul,pair_shift] at a
  have d := (rootNorm_shift_sub T v (shift T b f) f).trans_le move
  have l := (pair_le T hf (((hf.shift b).shift v).sub (hf.shift v))).trans
    (mul_le_mul_of_nonneg_left d (rootNorm_nn T f))
  rw [pair_sub_right T _ ((hf.shift b).shift v) (hf.shift v),← shift_mul,←conj,shift_mul] at l
  linarith only [(abs_le.mp a).2,(abs_le.mp l).2]

theorem smooth (hq : IsLaw q) (x : A → G) (hf : FiniteVec T f) (h : Posn k) (v : G)
    (move : ∀ a b, ∃ m : Posn k, m*h = D ((x a)⁻¹*(v*x b))*m ∧
      rootNorm T (shift T m f - f) ≤ e) :
    pair T f (shift T h f) ≤ sqNorm T (applyOp T D (P q x) f) + 2*(rootNorm T f * e) := by
  let y := applyOp T D (P q x) f
  have hy : FiniteVec T y := apply_finite T D _ hf
  have cs := (le_abs_self _).trans (pair_le T hy (hy.shift (D v)))
  rw [rootNorm_shift,←sq,rootNorm_sq] at cs
  refine le_trans ?_ (add_le_add cs le_rfl)
  rw [←sub_le_iff_le_add]
  unfold y
  rw [←apply_shift,apply_P,apply_P,pair_mix_left T q (fun a => hf.shift (D (x a)))]
  refine (hq.const _).symm.trans_le (wgt_mono hq.nn fun a => ?_)
  rw [pair_mix_right T _ q (fun b => (hf.shift (D v)).shift (D (x b)))]
  refine (hq.const _).symm.trans_le (wgt_mono hq.nn fun b => ?_)
  obtain ⟨m,eq,d⟩ := move a b
  have l := sub_le_iff_le_add.mpr (conjugate hf eq d)
  rw [pair_shift_left,←shift_mul,←shift_mul,←map_inv,←map_mul,←map_mul,mul_assoc,mul_comm (x b) v]
  exact l

#print axioms smooth
end ConcreteF.Windows.Observe
