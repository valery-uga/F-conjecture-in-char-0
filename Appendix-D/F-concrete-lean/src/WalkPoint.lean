import WalkBound

/-! Absolute and arithmetic bounds for a record, its third color and the inner segment. -/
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

def anchor (y : Bool) : Dom.Pair := (Mesh.bit (!y),0)
def ray (r : Record M L d) := anchor r.side - basePt r.pole

theorem anchor_short (y : Bool) (p : ℕ) : Light p (anchor y) := ⟨bit_short _ _,Short.zero _⟩

theorem ray_short (r : Record M L d) : Light (d+3) (ray r) :=
  (anchor_short _ _).sub (bp_short r.short)

theorem proj_anchor (s c : ℚ) (y : Bool) : project s c (anchor y) = Mesh.bit (!y) := by
  simp [project,anchor]

theorem anchor_colors (r : Record M L d) (col : colors χ) (rec' : r.occurs s₀ χ) :
    tricolor (χ (Dom.mark s₀ r.pole)) (χ (Dom.perturb s₀ r.pole r.shift))
      (χ (project s₀ r.pole (anchor r.side))) := by
  rw [rec'.1,rec'.2,proj_anchor]
  have all : ∀ a b c, tricolor a b c → tricolor c a b ∧ tricolor c b a := by decide +kernel
  have h := all _ _ _ col
  cases r.side
  · simpa [Mesh.bit] using h.1
  simpa [Mesh.bit] using h.2

theorem anchor_size (y : Bool) : Fits 1 (anchor y) := by
  cases y <;> norm_num [anchor,Fits,Mesh.bit]

theorem base_size (r : Record M L d) (mw : M ≤ w) :
    Fits ((w:ℚ)^2) (basePt r.pole) := by
  have low := r.legal.lo
  have high := r.legal.hi.trans (Nat.cast_le.mpr mw)
  have le : |1-r.pole| ≤ w := by rw [abs_of_neg (by linarith)]; linarith
  have pos : (1:ℚ) ≤ w := low.le.trans high
  refine ⟨le.trans (le_self_pow₀ pos (by decide : (2:ℕ) ≠ 0)),?_⟩
  change |r.pole*(1-r.pole)| ≤ _
  rw [abs_mul,abs_of_pos (zero_lt_one.trans low),sq]
  exact mul_le_mul high le (abs_nonneg _) (Nat.cast_nonneg _)

theorem ray_size (r : Record M L d) (mw : M ≤ w) (p : Fits 1 U) :
    Fits (limit w) (ray r - U) := by
  refine fits_mono (fits_diff (fits_diff (anchor_size r.side) (base_size r mw)) p) ?_
  unfold limit
  linarith only [Nat.cast_nonneg (α:=ℚ) w]

theorem ray_fit (r : Record M L d) (mw : M ≤ w) : Fits (limit w) (ray r) := by
  refine fits_mono (fits_diff (anchor_size r.side) (base_size r mw)) ?_
  unfold limit
  linarith only [Nat.cast_nonneg (α:=ℚ) w]

theorem shift_fit (r : Record M L d) (hl : 0 < L) : Fits 1 r.shift := by
  have q : radius L ≤ 1 := inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hl)
  exact fits_mono r.close (by linarith only [q])

theorem shift_limit (r : Record M L d) (hl : 0 < L) (w : ℕ) : Fits (limit w) r.shift :=
  fits_mono (shift_fit r hl) (one_le_pow₀ (by linarith only [Nat.cast_nonneg (α:=ℚ) w]))

#print axioms anchor_colors
end ConcreteF.Windows.Arch.Walk

