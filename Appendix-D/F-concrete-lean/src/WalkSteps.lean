import WalkPoint

/-! Admissible translation steps for both directed recurrences. -/
open scoped Classical NumberField
open ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy ConcreteF.Physical
open ConcreteF.TriEnergy.Positive (Family)
open ConcreteF.TriEnergy.Signed (atCore)
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.LinearChild (loss pos top)
open ConcreteF.Pencil (frame frameRow frame_colors frame_mass)
open RationalSections.Localization (AllPlaces placeNorm)
open RationalSections.Compactness (Paint)
open ExplicitCurve (E H P Size)
open RatFunc (C X)
noncomputable section
namespace ConcreteF.Windows.Arch.Walk
set_option maxHeartbeats 1100000
set_option maxRecDepth 4800
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
open Regular Observe Observe.Horizontal
variable {T : Table Ground} {p u b s r w x n d j t : ℕ} {τ δ η ρ : ℝ}
    {A B : T.Active → Prop} {m : Posn Ground} {v : AllPlaces Ground} {K : Size}

open NumberField (InfinitePlace)
open ConcreteF.TriEnergy.Residual.FixedField (sites_arch)
variable {ν : InfinitePlace Ground} {c : Ground} {q y : ℕ} {ε θ : ℝ}
variable {a e z h s₀ : ℚ}
open NumberField ConcreteF.CRT ConcreteF.Windows.Arch.Dom
variable {D L M N : ℕ} {i : ℤ}

open scoped BigOperators
variable {k : ℚ} {z₀ : Pair} {m' : ℕ}

variable {f g : ℚ} {χ : R → Fin 4} {Z : Finset ℚ}
variable {l S : ℕ}
open Mesh
open RationalSections.LabelHeight (runs lin sub_const)
open ConcreteF.SecondChart (sec timesX)
variable {c₀ c₁ : ℚ} {U V : Dom.Pair}
open JointWindow (Across)
variable {J : ℕ}

structure Sizes (M L d J w : ℕ) : Prop where
  big : primeP ≤ w
  ml : M ≤ w
  pos : 0 < L
  lw : L ≤ w
  dw : d+3 ≤ w
  jw : J ≤ w

def ahead (J w : ℕ) := radius (multiple J w)
def away (w : ℕ) := -radius (divider w)
def cap (w : ℕ) := jump 40 w

theorem cap_large (big : primeP ≤ w) : ceiling w + 9 ≤ cap w :=
  (SecondChart.plus_nine (p100 (big.trans ((jump 30).grows _)))).trans
    ((P_le_jump 0 _).trans (jump_comp (by decide : 0 < 40) (by decide : 30 < 40)))

theorem ahead_bound (big : primeP ≤ w) (J) : |ahead J w| ≤ radius (divider w) := by
  have h : 0 < multiple J w := (divider_pos big).trans_le (div_mul _ _)
  rw [ahead,abs_of_pos (inv_pos.mpr (Nat.cast_pos.mpr h))]
  exact radius_anti (big.trans ((jump 20).grows _)) (div_mul _ _)

theorem away_bound (big : primeP ≤ w) : |away w| ≤ radius (divider w) := by
  rw [away,abs_neg,abs_of_pos (radius_pos (d:=divider w) (big.trans ((jump 20).grows _)))]

theorem ahead_short (big : primeP ≤ w) (jw : J ≤ w) : Short (ceiling w + 2) (ahead J w) :=
  ((Short.nat (sub_price big jw).2).inv).mono (Nat.le_succ _)

theorem away_short (w : ℕ) : Short (ceiling w + 2) (away w) :=
  ((Short.nat (show divider w ≤ ceiling w from jump_order (by decide : 20 ≤ 30) w)).inv).neg

theorem step_allowed (big : primeP ≤ w) (jw : J ≤ w)
    (hu : Light w U) (size : Fits (limit w) U)
    (ha : Short (ceiling w+2) a) (le : |a| ≤ radius (divider w)) :
    allowedStep J w (a • U) := by
  intro i hi
  have iw := hi.le.trans jw
  have l := ((jump 30).grows w).trans (Nat.le_add_right _ 2)
  have t := (Short.nat (iw.trans l)).mul ha
  have high : ceiling w + 2 + 1 + 1 ≤ jump 3000 w := by
    have b := (cap_large big).trans (jump_order (by decide : 40 ≤ 3000) w)
    omega
  rw [smul_smul]
  exact ⟨(Light.smul t (hu.mono (l.trans (Nat.le_succ _)))).mono high,
    fits_mono (small_step big iw le size) (div_le_self (inv_nonneg.mpr (Nat.cast_nonneg _)) (by norm_num))⟩

theorem Sizes.both (cfg : Sizes M L d J w) (r : Record M L d) :
    allowedStep J w (ahead J w • r.shift) ∧ allowedStep J w (away w • ray r) :=
  ⟨step_allowed cfg.big cfg.jw (r.coef.mono ((Nat.le_add_right _ 3).trans cfg.dw))
    (shift_limit r cfg.pos _) (ahead_short cfg.big cfg.jw) (ahead_bound cfg.big _),
   step_allowed cfg.big cfg.jw ((ray_short r).mono cfg.dw)
    (ray_fit r cfg.ml) (away_short _) (away_bound cfg.big)⟩

#print axioms Sizes.both
end ConcreteF.Windows.Arch.Walk

