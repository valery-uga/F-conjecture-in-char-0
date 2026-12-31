import WalkInside

/-! Identifying the two return translations and paying for the line tests on the original table. -/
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

def origin (s : ℚ) (r : Record M L d) := Dom.mark s r.pole
def finish (s : ℚ) (r : Record M L d) := Dom.perturb s r.pole r.shift
def apex (s : ℚ) (r : Record M L d) := project s r.pole (anchor r.side)

theorem ahead_eq (s : ℚ) (r : Record M L d) (J w j : ℕ) :
    (j:R) * project s r.pole (ahead J w • r.shift) =
      (↑((j:ℚ)*ahead J w):R)*(finish s r - origin s r) := by
  rw [project_smul,finish,origin,Dom.perturb,Dom.mark,project_add,Rat.cast_mul,Rat.cast_natCast]
  ring

theorem away_eq (s : ℚ) (r : Record M L d) (w i : ℕ) :
    (i:R) * project s r.pole (away w • ray r) =
      (↑((i:ℚ)*away w):R)*(apex s r-origin s r) := by
  rw [project_smul,ray,project_sub,apex,origin,Dom.mark,Rat.cast_mul,Rat.cast_natCast]
  ring

def twoReturns (s : ℚ) (r : Record M L d) (J w : ℕ) (χ : R → Fin 4) :=
  returns χ J (project s r.pole (ahead J w • r.shift)) (apex s r) (apex s r) ∧
  returns χ J (project s r.pole (away w • ray r)) (origin s r) (finish s r)

theorem return_mem {u v z : R} (hu : u ∈ opSet omegaK (n+7))
    (hv : v ∈ opSet omegaK (n+7)) (hz : z ∈ opSet omegaK (n+7))
    (ha : Short n a) (room : n+10 ≤ actionDepth) :
    u+(a:R)*(v-z) ∈ opSet omegaK actionDepth :=
  opSet_mono _ room (opSet_add (opSet_mono _ (Nat.le_add_right _ 2) hu)
    (opSet_mul (ha.mono (Nat.le_add_right _ 8)) (opSet_sub hv hz)))

theorem Sizes.main_points (cfg : Sizes M L d J w) (r : Record M L d)
    (hs : Short d s₀) (le : cap w ≤ n) :
    origin s₀ r ∈ opSet omegaK (n+7) ∧ finish s₀ r ∈ opSet omegaK (n+7) ∧
    apex s₀ r ∈ opSet omegaK (n+7) := by
  have low := ((Nat.le_add_right _ 3).trans cfg.dw).trans (((jump 40).grows _).trans le)
  have a := hs.mono low
  have b := r.short.mono low
  exact ⟨project_mem (a.mono (Nat.le_add_right _ 3)) (b.mono (Nat.le_add_right _ 3))
      ((bp_short b).mono (Nat.le_succ _)),
    perturb_mem a b (r.coef.mono low),
    project_mem (a.mono (Nat.le_add_right _ 3)) (b.mono (Nat.le_add_right _ 3))
      (anchor_short _ _)⟩

theorem Sizes.scale_short (cfg : Sizes M L d J w)
    (le : cap w ≤ n) (hj : j < J) (ha : Short (ceiling w+2) a) :
    Short n ((j:ℚ)*a) := by
  have high := (cap_large cfg.big).trans le
  have p : j ≤ ceiling w := hj.le.trans (cfg.jw.trans ((jump 30).grows w))
  exact ((Short.nat (p.trans (Nat.le_add_right _ 2))).mul ha).mono (by omega)

#print axioms Sizes.main_points
end ConcreteF.Windows.Arch.Walk

