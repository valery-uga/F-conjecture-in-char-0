import RegularBound

/-!
# Coverage level independent of the desired motion error

The pointwise threshold in this version is paid for by a bound b
on the old coefficients and inverse loss. A larger numerical input
t may be chosen afterwards for the inverse movement tolerance. The
level stays fixed. One can therefore request a much smaller movement
error than the mass of the exceptional set.
-/
open scoped Classical
open ExplicitCurve (P E)
open ConcreteF.TriEnergy ConcreteF.TriEnergy.Residual.FixedField
noncomputable section
namespace ConcreteF.Windows.Regular
set_option maxHeartbeats 1000000
set_option maxRecDepth 4400
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

variable {u b t : ℕ} {T : Table Ground} {α η : ℝ}

theorem order_ready (big : primeP ≤ u) (lo : u ≤ b) (le : b ≤ t)
    (la : (b:ℝ)⁻¹ ≤ α) (ha : α ≤ 1) (he : (t:ℝ)⁻¹ ≤ η) :
    Ready u (E t) (overhead t) α (mark b) η (drift (frameSize (E t))) := by
  have bb := big.trans lo
  have tt := bb.trans le
  have ca := (WordEst.inv_mono (p100 bb) le).trans la
  have small := ready big (lo.trans le) ca ha he
  have level : (E t:ℝ)⁻¹ ≤ mark b :=
    WordEst.inv_mono ((p100 bb).trans (E.grows _)) (E.mono le)
  have xx := tt.trans (E.grows _)
  have a := reciprocal_frame xx
  have m : drift (frameSize (E t)) ≤ Signed.workError (mark b) α (starRate (E t)) η :=
    Signed.tolerance_lower (million (frame_big xx)) (a.trans level) (a.trans small.loss)
      (star_precision xx) (a.trans small.drift)
  have pos := (drift_rate (frame_big xx)).pos
  exact ⟨small.early, small.old, small.before,small.loss,ha,level,base_rate bb la,
    threshold_rate big lo la ha,small.drift,by linarith only [pos,m],small.paid⟩

theorem ordered (j : ℕ) (core : Core T) (big : primeP ≤ u) (lo : u ≤ b) (le : b ≤ t)
    (la : (b:ℝ)⁻¹ ≤ α) (ha : α ≤ 1) (he : (t:ℝ)⁻¹ ≤ η)
    (room : jump (j+8) t ≤ actionDepth) :
    Nonempty (Offer T (jump j) u (jump (j+8) t) α (mark b) η) := by
  have p := below ((big.trans lo).trans le) j
  obtain ⟨a⟩ := introduce (order_ready big lo le la ha he) core (jump j) (p.trans room)
  exact ⟨a.raise p⟩

def level (b : ℕ) (α : ℝ) := Signed.level (mark b) α

theorem level_bound (big : primeP ≤ b) (la : (b:ℝ)⁻¹ ≤ α) (ha : α ≤ 1) :
    0 < level b α ∧ level b α ≤ 1 ∧ (P (E b):ℝ)⁻¹ ≤ level b α := by
  have high := big.trans (E.grows _)
  have valid := WordEst.inv_pos_of (p100 high)
  have lb := (WordEst.inv_mono (p100 big) (E.grows _)).trans la
  have unit : (E b:ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast primeP_prime.pos.trans_le high)
  obtain ⟨h,k⟩ := Signed.level_bounds valid unit (valid.trans_le lb) ha
  have p := Signed.level_lower (million high) (le_refl ((E b:ℝ)⁻¹)) lb
  have cap : (E b:ℝ)^6 ≤ P (E b) := by exact_mod_cast Row.Sc.pow_le_P (p100 high) (by decide : 6 ≤ 125)
  have pos := (show 0 < (E b:ℝ) from inv_pos.mp valid)
  exact ⟨h,k,(inv_anti₀ (by positivity) cap).trans p⟩

#print axioms order_ready
#print axioms ordered
#print axioms level_bound
end ConcreteF.Windows.Regular
