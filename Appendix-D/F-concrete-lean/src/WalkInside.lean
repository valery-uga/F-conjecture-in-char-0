import WalkSteps

/-! All intermediate and connecting points are in the simultaneous activity region. -/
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

def along (r : Record M L d) (t : ℚ) := t • r.shift
def across (r : Record M L d) (t h : ℚ) := along r t + h • (ray r - along r t)

theorem Sizes.inside (cfg : Sizes M L d J w) (r : Record M L d)
    (hn : 0 < N) (nw : N ≤ ceiling w) (hj : j ≤ N)
    {i : ℕ} (hi : i < J) (le : cap w ≤ n) :
    Allowed n L M r.pole (along r (fraction j N)) ∧
    Allowed n L M r.pole (across r (fraction j N) ((i:ℚ)*away w)) := by
  have dw := cfg.dw
  have cap := (cap_large cfg.big).trans le
  have wc : w ≤ ceiling w := (jump 30).grows _
  have low : d ≤ n := by omega
  have iw := hi.le.trans cfg.jw
  let U := along r (fraction j N)
  have sh : Short (ceiling w+1) (fraction j N) :=
    (Short.nat (hj.trans nw)).div (Short.nat nw)
  have SU : Light (ceiling w+2) U :=
    Light.smul sh (r.coef.mono (by omega))
  have z : Short (ceiling w+3) ((i:ℚ)*away w) :=
    (Short.nat (by omega : i ≤ ceiling w+2)).mul (away_short w)
  have SV : Light (ceiling w+6) (across r (fraction j N) ((i:ℚ)*away w)) := by
    have a := ((ray_short r).mono (by omega : d+3 ≤ ceiling w+2)).sub SU
    exact ((SU.mono (Nat.le_add_right _ 2)).add (a.smul z)).mono (Nat.le_succ _)
  obtain ⟨t0,t1⟩ := frac_bounds hn hj
  have small : Fits (radius L/100) U := fits_part r.close t0 t1
  have v := fits_part (shift_fit r cfg.pos) t0 t1
  have e := small_step cfg.big iw (away_bound cfg.big) (ray_size r cfg.ml v)
  have q := plus_small cfg.big cfg.lw cfg.pos
  have pos : 0 ≤ radius L := inv_nonneg.mpr (Nat.cast_nonneg _)
  exact ⟨⟨r.legal,r.short.mono low,SU.mono (by omega),fits_mono small (by linarith only [pos])⟩,
    ⟨r.legal,r.short.mono low,SV.mono (by omega),fits_mono (fits_sum small e) (by linarith only [pos,q])⟩⟩

theorem along_eq (s : ℚ) (r : Record M L d) (t : ℚ) :
    Dom.perturb s r.pole (along r t) = toward (Dom.mark s r.pole)
      (Dom.perturb s r.pole r.shift) t := by
  rw [Dom.perturb,project_add,along,project_smul,toward,Dom.perturb,project_add,Dom.mark]
  ring

theorem across_eq (s : ℚ) (r : Record M L d) (t h : ℚ) :
    Dom.perturb s r.pole (across r t h) = toward
      (toward (Dom.mark s r.pole) (Dom.perturb s r.pole r.shift) t)
      (project s r.pole (anchor r.side)) h := by
  rw [←along_eq,across,ray,Dom.perturb,project_add,project_add,project_smul,
    project_sub,project_sub,toward,Dom.perturb,project_add]
  ring

#print axioms Sizes.inside
end ConcreteF.Windows.Arch.Walk

